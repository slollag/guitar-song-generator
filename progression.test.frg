#lang forge/temporal
open "progression.frg"
open "fretboard.frg"


test suite for wellformed_progression {

    // all shape matches chord being played
    assert{
        some s: State | wellformed_shape[s.shape, s.chord] and
        wellformed_progression
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: shape not matches chord: degree should >= 1 and <= 6
    // takes too long to run
    /*
    assert {
        some s: Shape | 
            some c: Chord | 
                all f: Int | 
                    ((f < 1 or f > 6) implies some s.fret_shape[f]) and wellformed_progression
    } is unsat for exactly 5 Int
    */

    // chord switches from state to state
    assert{
        {State.chord.note1' + State.chord.note2' + State.chord.note3'} != {State.chord.note1 + State.chord.note2 + State.chord.note3} and
        wellformed_progression
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: there exist chord that no switches from state to state
    assert{
        some s: State |{s.chord.note1' + s.chord.note2' + s.chord.note3'} = {s.chord.note1 + s.chord.note2 + s.chord.note3} and
        wellformed_progression
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // there exist minor chord
    assert{
        some s: State | minor_chord[s.chord] and wellformed_progression
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: there exist chord that is neither major nor minor
    // takes too long to run
    /*
    assert{
        some s: State | (not minor_chord[s.chord] and not major_chord[s.chord]) and wellformed_progression
    } is unsat for 5 Int, 1 Chord, 1 Shape
    */
}


test suite for wellformed_diatonic{

    // note[1] should be the root of the key
    assert{
        one d : DiatonicScale | d.to_note[1] = d.root and wellformed_diatonic
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: note[1] is not the root of the key which is unsat
    assert{
        one d : DiatonicScale | d.to_note[1] != d.root and wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // 1->2 whole step (2 frets)
    assert {
        one d : DiatonicScale |
            let n1 = (d.to_note[1]).order, 
                n2 = (d.to_note[2]).order |
            not (n2 - n1 = 2 or remainder[add[subtract[n2, n1], 12],12] = 2)
            and wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // counter example: 1->2 whole step is 1 frets. 2-1 = 1
    assert {
        some d : DiatonicScale |
            (d.to_note[1]).order = 1 and (d.to_note[2]).order = 2 and
            wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // 1->2 whole step (2 frets) 3-1 = 2
    assert {
        some d : DiatonicScale |
            (d.to_note[1]).order = 1 and (d.to_note[2]).order = 3 and
            wellformed_diatonic
    } is sat for 5 Int, 1 Chord, 1 Shape

    // 2->3 whole step (2 frets)
    assert {
        one d : DiatonicScale |
            let n1 = (d.to_note[2]).order, 
                n2 = (d.to_note[3]).order |
            not (n2 - n1 = 2 or remainder[add[subtract[n2, n1], 12],12] = 2)
            and wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // counter example: 2->3 whole step (0 frets) 1-1 = 0
    assert {
        some d : DiatonicScale |
            (d.to_note[2]).order = 1 and (d.to_note[3]).order = 1 and
            wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // 2->3 whole step (2 frets) 4-2 = 2
    assert {
        some d : DiatonicScale |
            (d.to_note[2]).order = 2 and (d.to_note[3]).order = 4 and
            wellformed_diatonic
    } is sat for 5 Int, 1 Chord, 1 Shape

    // 3->4 half step (1 fret)
    assert {
        one d : DiatonicScale |
            let n1 = (d.to_note[3]).order, 
                n2 = (d.to_note[4]).order |
                not (n2 - n1 = 1 or remainder[add[subtract[n2, n1], 12],12] = 1)
                and wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // counter example 3->4 => 0-0=0
    assert {
        some d : DiatonicScale |
            (d.to_note[3]).order = 0 and (d.to_note[4]).order = 0 and
            wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // 3->4 half step (1 fret) 3-2=1
    assert {
        some d : DiatonicScale |
            (d.to_note[3]).order = 2 and (d.to_note[4]).order = 3 and
            wellformed_diatonic
    } is sat for 5 Int, 1 Chord, 1 Shape

    // 4->5 whole step
    assert {
        one d : DiatonicScale |
            let n1 = (d.to_note[4]).order, 
                n2 = (d.to_note[5]).order |
                not (n2 - n1 = 2 or remainder[add[subtract[n2, n1], 12],12] = 2)
                and wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // counter example: 4->5 whole step but 5-0=5 not 2
    assert {
        some d : DiatonicScale |
            (d.to_note[4]).order = 0 and (d.to_note[5]).order = 5 and
            wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // 4->5 whole step 3-1=2
    assert {
        some d : DiatonicScale |
            (d.to_note[4]).order = 1 and (d.to_note[5]).order = 3 and
            wellformed_diatonic
    } is sat for 5 Int, 1 Chord, 1 Shape

    // 5->6 whole step
    assert {
        one d : DiatonicScale |
            let n1 = (d.to_note[5]).order, 
                n2 = (d.to_note[6]).order |
                not (n2 - n1 = 2 or remainder[add[subtract[n2, n1], 12],12] = 2)
                and wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // counter example: 5->6 should be whole step but 7-0=7 not 2
    assert {
        some d : DiatonicScale |
            (d.to_note[5]).order = 0 and (d.to_note[6]).order = 7 and
            wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // 5->6 whole step. 5-3=2
    assert {
        some d : DiatonicScale |
            (d.to_note[5]).order = 3 and (d.to_note[6]).order = 5 and
            wellformed_diatonic
    } is sat for 5 Int, 1 Chord, 1 Shape

    // 6->7 whole step
    assert {
        one d : DiatonicScale |
            let n1 = (d.to_note[6]).order, 
                n2 = (d.to_note[7]).order |
                not (n2 - n1 = 2 or remainder[add[subtract[n2, n1], 12],12] = 2)
                and wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // counter example: 6->7 whole step but 7-0=7 not 2
    assert {
        some d : DiatonicScale |
            (d.to_note[6]).order = 0 and (d.to_note[7]).order = 1 and
            wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // 6->7 whole step. 5-3=2
    assert {
        some d : DiatonicScale |
            (d.to_note[6]).order = 3 and (d.to_note[7]).order = 5 and
            wellformed_diatonic
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: valid degree is 1 to 7 so no d greater than 7
    assert{
        some d: Int | d > 7 and some DiatonicScale.to_note[d] and wellformed_diatonic
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // valid degree is 1 to 7 so 5 is acceptable
    assert{
        some d: Int | d = 5 and some DiatonicScale.to_note[d] and wellformed_diatonic
    } is sat for 5 Int, 1 Chord, 1 Shape
}

test suite for diatonic_proression {

    // always play notes in the key
    assert{
        let notes_in_key = {
        DiatonicScale.to_note[1] + 
        DiatonicScale.to_note[2] + 
        DiatonicScale.to_note[3] + 
        DiatonicScale.to_note[4] +
        DiatonicScale.to_note[5] + 
        DiatonicScale.to_note[6] + 
        DiatonicScale.to_note[7]} | 
        some s: State | {
            {s.chord.note1 + s.chord.note2 + s.chord.note3} in notes_in_key
            diatonic_proression
        }
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: notes not play in the key
    assert{
        let notes_in_key = {
            DiatonicScale.to_note[1] + 
            DiatonicScale.to_note[2] + 
            DiatonicScale.to_note[3] + 
            DiatonicScale.to_note[4] +
            DiatonicScale.to_note[5] + 
            DiatonicScale.to_note[6] + 
            DiatonicScale.to_note[7]} | 
            some s: State | {
                {s.chord.note1 + s.chord.note2 + s.chord.note3} not in notes_in_key
                diatonic_proression
            }
    } is unsat for 5 Int, 1 Chord, 1 Shape
    
}

test suite for pop_progression {

    // only use I, IV, V, vi chords so I is acceptable
    assert{
        some s: State | s.chord.note1 = DiatonicScale.to_note[1]
        pop_progression
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: used chords II
    assert{
        some s: State | {
            s.chord.note1 = DiatonicScale.to_note[2]
            s.chord.note1 != DiatonicScale.to_note[1]
            s.chord.note1 != DiatonicScale.to_note[4]
            s.chord.note1 != DiatonicScale.to_note[5]
            s.chord.note1 != DiatonicScale.to_note[6]
        }
        pop_progression
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // start on tonic
    assert{
        some s: State | s.chord.note1 = DiatonicScale.root
        pop_progression
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: there exist case that is not start on tonic
    assert{
        some s: State | s.chord.note1 != DiatonicScale.root
        pop_progression
    } is unsat for 5 Int, 1 Chord, 1 Shape

    // dominant chord (V) appear
    assert{
        some s: State | s.chord.note1 = DiatonicScale.to_note[5]
        pop_progression
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: dominant chord (V) never appear
    assert{
        always {State.chord.note1 != DiatonicScale.to_note[5]}
        pop_progression
    } is unsat for 5 Int, 1 Chord, 1 Shape
}

test suite for jazz_progression{

    // include a ii-V-I
    assert{
        some s: State | {
            s.chord.note1 = DiatonicScale.to_note[2]
            next_state s.chord.note1 = DiatonicScale.to_note[5]
            next_state next_state s.chord.note1 = DiatonicScale.to_note[1]
        }
        jazz_progression
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: never include a ii-V-I
    assert{
        always {
            State.chord.note1 != DiatonicScale.to_note[2]
            next_state State.chord.note1 != DiatonicScale.to_note[5]
            next_state next_state State.chord.note1 != DiatonicScale.to_note[1]
        }
        jazz_progression
    } is unsat for 5 Int, 1 Chord, 1 Shape
}

test suite for blues_progression{

    // there exist chords:  I->IV->I->V->IV->I->V
    assert{
        some s: State | {
            s.chord.note1 = DiatonicScale.to_note[1]
            next_state s.chord.note1 = DiatonicScale.to_note[4]
            next_state next_state s.chord.note1 = DiatonicScale.to_note[1]
            next_state next_state next_state s.chord.note1 = DiatonicScale.to_note[5]
            next_state next_state next_state next_state s.chord.note1 = DiatonicScale.to_note[4]
            next_state next_state next_state next_state next_state s.chord.note1 = DiatonicScale.to_note[1]
            next_state next_state next_state next_state next_state next_state s.chord.note1 = DiatonicScale.to_note[5]
        }
        blues_progression
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: never exist chords:  I->IV->I->V->IV->I->V
    assert{
        always {
            State.chord.note1 != DiatonicScale.to_note[1]
            next_state State.chord.note1 != DiatonicScale.to_note[4]
            next_state next_state State.chord.note1 != DiatonicScale.to_note[1]
            next_state next_state next_state State.chord.note1 != DiatonicScale.to_note[5]
            next_state next_state next_state next_state State.chord.note1 != DiatonicScale.to_note[4]
            next_state next_state next_state next_state next_state State.chord.note1 != DiatonicScale.to_note[1]
            next_state next_state next_state next_state next_state next_state State.chord.note1 != DiatonicScale.to_note[5]
        }
        blues_progression
    } is unsat for 5 Int, 1 Chord, 1 Shape
}

test suite for common_hiphop_progression{

    // I-V-vi-IV exist
    assert{
        some s: State | {
            s.chord.note1 = DiatonicScale.to_note[1]
            next_state s.chord.note1 = DiatonicScale.to_note[4]
            next_state next_state s.chord.note1 = DiatonicScale.to_note[6]
        }
        common_hiphop_progression
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: never include the I-V-vi-IV progression and i-VI-v-i
    assert{
        always{
           {
            State.chord.note1 != DiatonicScale.to_note[1]
            next_state State.chord.note1 != DiatonicScale.to_note[4]
            next_state next_state State.chord.note1 != DiatonicScale.to_note[6]
            next_state next_state next_state State.chord.note1 != DiatonicScale.to_note[4]
           } and {
            State.chord.note1 != DiatonicScale.to_note[1]
            next_state State.chord.note1 != DiatonicScale.to_note[6]
            next_state next_state State.chord.note1 != DiatonicScale.to_note[5]
            next_state next_state next_state State.chord.note1 != DiatonicScale.to_note[1]
           }
        }
        common_hiphop_progression
    } is unsat for 5 Int, 1 Chord, 1 Shape
}

test suite for relaxed_pop{

    // Core pop chords (I, IV, V, vi) must appear
    assert{
        some s: State | {
            s.chord.note1 = DiatonicScale.to_note[1]
            s.chord.note1 = DiatonicScale.to_note[4]
            s.chord.note1 = DiatonicScale.to_note[5]
            s.chord.note1 = DiatonicScale.to_note[6]
        }
        relaxed_pop
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: Core pop chords (I, IV, V, vi) never appear
    assert{
        always{
            State.chord.note1 != DiatonicScale.to_note[1]
            State.chord.note1 != DiatonicScale.to_note[4]
            State.chord.note1 != DiatonicScale.to_note[5]
            State.chord.note1 != DiatonicScale.to_note[6]
        }
        pop_progression
    } is unsat for 5 Int, 1 Chord, 1 Shape
}

test suite for relaxed_jazz{

    // IV occurs, then later V, then later I
    assert{
        some s: State | {
            State.chord.note1 = DiatonicScale.to_note[4]
            eventually{State.chord.note1 = DiatonicScale.to_note[5]
            eventually{State.chord.note1 = DiatonicScale.to_note[1]}}
        }
        relaxed_jazz
    } is sat for 5 Int, 1 Chord, 1 Shape

    // counter example: never have IV/II occurs, then later V, then later I is still relax jazz
    assert{
        no s: State | {
            eventually{State.chord.note1 = DiatonicScale.to_note[2] or State.chord.note1 = DiatonicScale.to_note[4]
            eventually{State.chord.note1 = DiatonicScale.to_note[5]
            eventually{State.chord.note1 = DiatonicScale.to_note[1]}}}
        }
        relaxed_jazz
    } is unsat for 5 Int, 1 Chord, 1 Shape
}
