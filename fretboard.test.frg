#lang forge/temporal
open "fretboard.frg"

test suite for major_chord {

    // counter example: 3 semitones in between with first/second note: but we have 6-1 = 5
    assert {
        false_diff
    } is unsat for exactly 5 Int

    // 3 semitones in between with first/second note: 4-0 = 4
    assert {
        correct_diff
    } is sat for exactly 5 Int
}

pred false_diff {
    some c: Chord | {
        c.note1.order = 6 and
        c.note2.order = 1 and
        major_chord[c]
    }
} 
pred correct_diff {
    some c: Chord | {
        c.note1.order = 0 and
        c.note2.order = 4 and
        major_chord[c]
    }
} 


test suite for minor_chord {

    // counter example: note1 - note2 should be 3 but we have 8-6=2
    assert {
        false_minor_chord
    } is unsat for exactly 5 Int

    // similar to major chord but have minor third
    assert {
        correct_minor_chord
    } is sat for exactly 5 Int
}

pred false_minor_chord {
    some c: Chord | {
        c.note1.order = 6 and
        c.note2.order = 8 and
        minor_chord[c]
    }
} 
pred correct_minor_chord {
    some c: Chord | {
        c.note1.order = 6 and
        c.note2.order = 9 and
        c.note3.order = 1 and
        minor_chord[c]
    }
} 

test suite for x_major_chord {

    // specify a major chord with a root note
    assert {
        some n: Note, c: Chord | x_major_chord[n, c]
    } is sat for exactly 5 Int

    // counter example: specify a major chord but is not root note
    assert {
        some n: Note, c: Chord | 
            c.note1 != n and x_major_chord[n, c]
    } is unsat for exactly 5 Int
}

test suite for x_minor_chord {

    // specify a minor chord with a root note
    assert {
        some n: Note, c: Chord | x_minor_chord[n, c]
    } is sat for exactly 5 Int

    // counter example: specify a minor chord but is not root note
    assert {
        some n: Note, c: Chord | 
            c.note1 != n and x_minor_chord[n, c]
    } is unsat for exactly 5 Int
}

test suite for wellformed_fretboard {

    // counter example: have G for first string
    assert {
        Fretboard.frets[1][0] = G and
        wellformed_fretboard
    } is unsat for exactly 3 Chord, 3 Shape, 5 Int

    // have E for first string which is acceptable since first string can be 
    // Cs + D + Ds + E + F + Fs
    // takes too long to run
    /*
    assert {
        Fretboard.frets[1][0] = E
        wellformed_fretboard
    } is sat for exactly 3 Chord, 3 Shape, 5 Int
    */

    // counter example: remainder is 2 but should be 1
    assert {
        let cur_note = Fretboard.frets[1][1] |
            let prev_note = Fretboard.frets[1][0] |
                remainder[add[subtract[cur_note.order, prev_note.order], 12], 12] = 2
        wellformed_fretboard
     } is unsat for exactly 5 Int

    // counter example: only frets 0 to 11 and strings 1 to 6 so 12 is unacceptable
    assert {
        some Fretboard.frets[1][12]
        wellformed_fretboard
    } is unsat for exactly 5 Int

    // only frets 0 to 11 and strings 1 to 6
    // takes too long to run
    /*
    assert {
        all fret: {0+1+2+3+4+5+6+7+8+9+10+11}, str: {1+2+3+4+5+6} | 
            some Fretboard.frets[str][fret]
        wellformed_fretboard
    } is sat for exactly 5 Int
    */
    
}

test suite for wellformed_shape {

    // only six strings corresponding to guitar
    assert {
        some s: Shape | 
            some c: Chord | 
                all f: Int | 
                    ((f >= 1 and f <= 6) implies some s.fret_shape[f]) and wellformed_shape[s, c]
    } is sat for exactly 5 Int

    // counter example: invalid fret number
    assert {
        some s: Shape | 
            some c: Chord | 
                all f: Int | 
                    ((f < 1 or f > 6) implies some s.fret_shape[f]) and wellformed_shape[s, c]
    } is unsat for exactly 5 Int

    // the note played by each string is a note of the chord being played
    assert {
        all s: Shape, c: Chord | 
            let all_notes = { 
                Fretboard.frets[1][s.fret_shape[1]] + 
                Fretboard.frets[2][s.fret_shape[2]] + 
                Fretboard.frets[3][s.fret_shape[3]] + 
                Fretboard.frets[4][s.fret_shape[4]] + 
                Fretboard.frets[5][s.fret_shape[5]] + 
                Fretboard.frets[6][s.fret_shape[6]]
            } | 
                wellformed_shape[s, c] => all_notes = {c.note1 + c.note2 + c.note3}
    } is sat for exactly 5 Int

    // counter example: not all three chord notes being played
    assert {
        some s: Shape, c: Chord | 
            let all_notes = { 
                Fretboard.frets[1][s.fret_shape[1]] + 
                Fretboard.frets[2][s.fret_shape[2]] + 
                Fretboard.frets[3][s.fret_shape[3]] + 
                Fretboard.frets[4][s.fret_shape[4]] + 
                Fretboard.frets[5][s.fret_shape[5]] + 
                Fretboard.frets[6][s.fret_shape[6]]
            } | 
                some n: all_notes | 
                    n not in {c.note1 + c.note2 + c.note3} and wellformed_shape[s, c]
    } is unsat for exactly 5 Int

    // use consecutive 4 frets
    assert {
        all s: Shape | 
            some c: Chord | 
                let all_frets = {
                    s.fret_shape[1] + s.fret_shape[2] + s.fret_shape[3] + 
                    s.fret_shape[4] + s.fret_shape[5] + s.fret_shape[6]
                } |
                    subtract[max[all_frets], min[(all_frets - 0)]] < 4 and wellformed_shape[s, c]
    } is sat for exactly 5 Int

    // counter example: use consecutive 5 frets
    assert {
        no s: Shape, c: Chord | 
            let all_frets = {
                s.fret_shape[1] + s.fret_shape[2] + s.fret_shape[3] + 
                s.fret_shape[4] + s.fret_shape[5] + s.fret_shape[6]
            } |
                subtract[max[all_frets], min[(all_frets - 0)]] >= 4 and wellformed_shape[s, c]
    } is sat for exactly 5 Int

    // use at least 5 strings
    assert {
        no s: Shape, c: Chord | 
            #{f: Int | not no s.fret_shape[f]} < 5 and wellformed_shape[s, c]
    } is sat for exactly 5 Int

    // couner example: strings less than 5
    assert {
        some s: Shape, c: Chord | 
            #{f: Int | not no s.fret_shape[f]} < 5 and wellformed_shape[s, c]
    } is unsat for exactly 5 Int

    // use at least 2 open strings
    assert {
        no s: Shape, c: Chord | 
            #{f: Int | s.fret_shape[f] = 0} < 2 and wellformed_shape[s, c]
    } is sat for exactly 5 Int

    // counter example: use less than 2 open strings
    assert {
        some s: Shape, c: Chord | 
            #{f: Int | s.fret_shape[f] = 0} < 2 and wellformed_shape[s, c]
    } is unsat for exactly 5 Int

    // only use consecutive strings, no gaps
    assert {
        all s: Shape | 
            some c: Chord | 
            let played = {f: Int | not no s.fret_shape[f]} | 
                (max[played] - min[played] + 1 = #played and wellformed_shape[s, c])
    } is sat for exactly 5 Int
}


