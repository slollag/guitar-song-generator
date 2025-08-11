#lang forge/temporal
// this file doesn't run temporal traces, only adding var to sigs for progression use

// notes
abstract sig Note {
    order: one Int
}
one sig A, As, B, C, Cs, D, Ds, E, F, Fs, G, Gs extends Note {}

// assign each note to an int
pred wellformed_notes {
    A.order = 9
    As.order = 10
    B.order = 11
    C.order = 0
    Cs.order = 1
    D.order = 2
    Ds.order = 3
    E.order = 4
    F.order = 5
    Fs.order = 6
    G.order = 7
    Gs.order = 8
}

// fretboard
one sig Fretboard {
    // pfunc: [string][fret] -> Note
    frets: pfunc Int -> Int -> Note
}

// wellformed freboard
pred wellformed_fretboard {
    // map on an allowable alternate tunings
    // first string (high E)
    Fretboard.frets[1][0] in {Cs + D + Ds + E + F + Fs}
    // second string (B string)
    Fretboard.frets[2][0] in {Gs + A + As + B + C + Cs}
    // third string (G string)
    Fretboard.frets[3][0] in {Ds + E + F + Fs + G + Gs}
    // fourth string (D string)
    Fretboard.frets[4][0] in {As + B + C + Cs + D + Ds}
    // fifth string (A string)
    Fretboard.frets[5][0] in {F + Fs + G + Gs + A + As}
    // sixth string (low E string)
    Fretboard.frets[6][0] in {C + Cs + D + Ds + E + F}

    // standard tuning for debugging
    // Fretboard.frets[1][0] = E
    // Fretboard.frets[2][0] = B
    // Fretboard.frets[3][0] = G
    // Fretboard.frets[4][0] = D
    // Fretboard.frets[5][0] = A
    // Fretboard.frets[6][0] = E

    // specify chromatic-ness of fretboard
    all str: {1+2+3+4+5+6} | {
        all fret: {1+2+3+4+5+6+7+8+9+10+11} | {
            let cur_note = Fretboard.frets[str][fret] | {
                let prev_note = Fretboard.frets[str][subtract[fret, 1]] | {
                    remainder[add[subtract[cur_note.order, prev_note.order], 12], 12] = 1
                }
            }
        }
    }

    // only frets 0 to 11 and strings 1 to 6
    all fret, str: Int | {
        (fret < 0 or fret > 11 or str < 1 or str > 6) implies {
            no Fretboard.frets[str][fret]
        }
    }
    // enforce every valid fret has a note
    all fret: {0+1+2+3+4+5+6+7+8+9+10+11}, str: {1+2+3+4+5+6} | some Fretboard.frets[str][fret]
}

// chords
// each chord has three notes
sig Chord {
    // root
    var note1: one Note,
    // third
    var note2: one Note,
    // fifth
    var note3: one Note
}

// make chord a major chord
pred major_chord[c: Chord] {
    // first node is root, three semitones in between with second note (the third), etc
    // written to keep bitwith at 5
    subtract[c.note2.order, c.note1.order] < 0 => {
        remainder[add[subtract[c.note2.order, c.note1.order], 12], 12] = 4
    } else {
        subtract[c.note2.order, c.note1.order] = 4
    }

    subtract[c.note3.order, c.note2.order] < 0 => {
        remainder[add[subtract[c.note3.order, c.note2.order], 12], 12] = 3
    } else {
        subtract[c.note3.order, c.note2.order] = 3
    }
}

// specify a major chord with a root note
pred x_major_chord[n: Note, c: Chord] {
    c.note1 = n
    major_chord[c]
}

// make chord a minor chord
pred minor_chord[c: Chord] {
    // similar to major chord, but middle note is one lower (minor third)
    // written to keep bitwith at 5
    subtract[(c.note2.order), (c.note1.order)] < 0 => {
        remainder[add[subtract[c.note2.order, c.note1.order], 12], 12] = 3
    } else {
        subtract[c.note2.order, c.note1.order] = 3
    }

    subtract[c.note3.order, c.note2.order] < 0 => {
        remainder[add[subtract[c.note3.order, c.note2.order], 12], 12] = 4
    } else {
        subtract[c.note3.order, c.note2.order] = 4
    }
}

// specify a minor chord with a root note
pred x_minor_chord[n:Note, c: Chord] {
    c.note1 = n
    minor_chord[c]
}

// a chord shape, each string has an Int corresponding to the
// fret that shoud be fingered, or none if not using that string
// Update to use a pfunc here, so we can access the notes from number
sig Shape {
    // string number to fret number
    var fret_shape: pfunc Int -> Int
}

// A shape corresponds to a chord
pred wellformed_shape[s: Shape, c: Chord] {
    // every string in the shape either isn't being played, or has a valid fret number
    // and only six strings corresponding to guitar
    //    no value in pfunc means not being played, 0 is open string, 1 first fret and so on
    all f: Int | {
        (f < 1 or f > 6) implies no s.fret_shape[f]
        (not no s.fret_shape[f]) implies {
            s.fret_shape[f] >= 0 and s.fret_shape[f] <= 6
        }
    }

    // the note played by each string is a note of the chord being played, with
    // all three chord notes being played
    // Implementation allows chord inversions
    let all_notes = {Fretboard.frets[1][s.fret_shape[1]] + Fretboard.frets[2][s.fret_shape[2]] + Fretboard.frets[3][s.fret_shape[3]] +
                        Fretboard.frets[4][s.fret_shape[4]] + Fretboard.frets[5][s.fret_shape[5]] + Fretboard.frets[6][s.fret_shape[6]]} | {
                            
        all_notes = {c.note1 + c.note2 + c.note3}
    }

    // only use consecutive 4 frets (so playable by your hand), but always allow open strings
    let all_frets = {s.fret_shape[1] + s.fret_shape[2] + s.fret_shape[3] + s.fret_shape[4] + s.fret_shape[5] + s.fret_shape[6]} | {
        subtract[max[all_frets], min[(all_frets - 0)]] < 4
    }

    // use at least 5 strings
    #{f: Int | not no s.fret_shape[f]} >= 5

    // use at least 2 open strings (could be changed based on your preference)
    #{f: Int | s.fret_shape[f] = 0} >= 2

    // only use consecutive strings, no gaps
    all f, g: Int | {
        (f < g and not no s.fret_shape[f] and not no s.fret_shape[g]) implies {
            all h: Int | (f < h and h < g) implies not no s.fret_shape[h]
        }
    }
}

// run {wellformed_notes
//     wellformed_fretboard} for exactly 5 Int

// find chord shapes of any major chord
// run {
//     wellformed_notes
//     wellformed_fretboard
//     some c: Chord, s: Shape | {
//         major_chord[c]
//         wellformed_shape[s, c]
//     }
// } for exactly 1 Chord, 1 Shape, 5 Int

// I wanna play riptide but idk how to play the chords, forge help me out
run {
    wellformed_notes
    wellformed_fretboard

    // Am
    some c: Chord, s: Shape | {
        x_minor_chord[A, c]
        wellformed_shape[s, c]
    }

    // G
    some c: Chord, s: Shape | {
        x_major_chord[G, c]
        wellformed_shape[s, c]
    }

    // C
    some c: Chord, s: Shape | {
        x_major_chord[C, c]
        wellformed_shape[s, c]
    }
} for exactly 3 Chord, 3 Shape, 5 Int