#lang forge/temporal
open "fretboard.frg"
option run_sterling "music_table.js"
option max_tracelength 12
option min_tracelength 4

// current state of a song on a guitar: 
// chord being played and how it's being played
one sig State {
    var chord: one Chord,
    var shape: one Shape
}

// bare minimum what a basic chord progression is:
//      - shape matches chord being played
//      - chord switches from state to state
//      - chords are either major or minor
pred wellformed_progression {
    always wellformed_shape[State.shape, State.chord]
    always {State.chord.note1' + State.chord.note2' + State.chord.note3'} != {State.chord.note1 + State.chord.note2 + State.chord.note3}
    always (minor_chord[State.chord] or major_chord[State.chord])
}

// now we will try and constrain an acceptable chord progression for a song:
// define diatonic scale
one sig DiatonicScale {
    root: one Note, // root of key
    to_note: pfunc Int -> Note // to_note[degree(number in scale)] -> Note
}
pred wellformed_diatonic {
    DiatonicScale.to_note[1] = DiatonicScale.root

    // 1->2 whole step (2 frets)
    subtract[(DiatonicScale.to_note[2]).order, (DiatonicScale.to_note[1]).order] < 0 => {
        remainder[add[subtract[(DiatonicScale.to_note[2]).order, (DiatonicScale.to_note[1]).order], 12], 12] = 2
    } else {
        subtract[(DiatonicScale.to_note[2]).order, (DiatonicScale.to_note[1]).order] = 2
    }

    // 2->3 whole step
    subtract[(DiatonicScale.to_note[3]).order, (DiatonicScale.to_note[2]).order] < 0 => {
        remainder[add[subtract[(DiatonicScale.to_note[3]).order, (DiatonicScale.to_note[2]).order], 12], 12] = 2
    } else {
        subtract[(DiatonicScale.to_note[3]).order, (DiatonicScale.to_note[2]).order] = 2
    }

    // 3->4 half step (1 fret)
    subtract[(DiatonicScale.to_note[4]).order, (DiatonicScale.to_note[3]).order] < 0 => {
        remainder[add[subtract[(DiatonicScale.to_note[4]).order, (DiatonicScale.to_note[3]).order], 12], 12] = 1
    } else {
        subtract[(DiatonicScale.to_note[4]).order, (DiatonicScale.to_note[3]).order] = 1
    }

    // 4->5 whole step
    subtract[(DiatonicScale.to_note[5]).order, (DiatonicScale.to_note[4]).order] < 0 => {
        remainder[add[subtract[(DiatonicScale.to_note[5]).order, (DiatonicScale.to_note[4]).order], 12], 12] = 2
    } else {
        subtract[(DiatonicScale.to_note[5]).order, (DiatonicScale.to_note[4]).order] = 2
    }

    // 5->6 whole step
    subtract[(DiatonicScale.to_note[6]).order, (DiatonicScale.to_note[5]).order] < 0 => {
        remainder[add[subtract[(DiatonicScale.to_note[6]).order, (DiatonicScale.to_note[5]).order], 12], 12] = 2
    } else {
        subtract[(DiatonicScale.to_note[6]).order, (DiatonicScale.to_note[5]).order] = 2
    }

    // 6->7 whole step
    subtract[(DiatonicScale.to_note[7]).order, (DiatonicScale.to_note[6]).order] < 0 => {
        remainder[add[subtract[(DiatonicScale.to_note[7]).order, (DiatonicScale.to_note[6]).order], 12], 12] = 2
    } else {
        subtract[(DiatonicScale.to_note[7]).order, (DiatonicScale.to_note[6]).order] = 2
    }

    // only valid degrees
    all d: Int | {
        (d < 1 or d > 7) implies {
            no DiatonicScale.to_note[d]
        } else {
            some DiatonicScale.to_note[d]
        }
    }
}

// now using diatonic scale, we can constrain a progression in a diatonic key:
// - simply always be playing notes in the key
pred diatonic_proression {
    let notes_in_key = {DiatonicScale.to_note[1] + DiatonicScale.to_note[2] + DiatonicScale.to_note[3] + DiatonicScale.to_note[4] +
                        DiatonicScale.to_note[5] + DiatonicScale.to_note[6] + DiatonicScale.to_note[7]} | {

        always {State.chord.note1 + State.chord.note2 + State.chord.note3} in notes_in_key
    }
}

// now building off this further, we can constrain more specific chord progressions
// in a diatonic key specific to some genres
pred pop_progression {
    // only use I, IV, V, vi chords
    always {
        State.chord.note1 = DiatonicScale.to_note[1] or
        State.chord.note1 = DiatonicScale.to_note[4] or
        State.chord.note1 = DiatonicScale.to_note[5] or
        State.chord.note1 = DiatonicScale.to_note[6]
    }

    // start on tonic
    State.chord.note1 = DiatonicScale.root

    // dominant chord (V) should appear at least once
    eventually State.chord.note1 = DiatonicScale.to_note[5]
}

pred jazz_progression {
    // (extremely oversimplified, sorry jazz lovers)
    // must include a ii-V-I
    eventually {
        State.chord.note1 = DiatonicScale.to_note[2]

        next_state State.chord.note1 = DiatonicScale.to_note[5]

        next_state next_state State.chord.note1 = DiatonicScale.to_note[1]
    }
}

pred blues_progression {
    // The blues chord progression uses three chords in order: I->IV->I->V->IV->I->V
    State.chord.note1 = DiatonicScale.to_note[1]
    next_state State.chord.note1 = DiatonicScale.to_note[4]
    next_state next_state State.chord.note1 = DiatonicScale.to_note[1]
    next_state next_state next_state State.chord.note1 = DiatonicScale.to_note[5]
    next_state next_state next_state next_state State.chord.note1 = DiatonicScale.to_note[4]
    next_state next_state next_state next_state next_state State.chord.note1 = DiatonicScale.to_note[1]
    next_state next_state next_state next_state next_state next_state State.chord.note1 = DiatonicScale.to_note[5]
}

pred common_hiphop_progression {
    // common ones include the I-V-vi-IV progression and i-VI-v-i. 
    eventually {
        {
            State.chord.note1 = DiatonicScale.to_note[1]
            next_state State.chord.note1 = DiatonicScale.to_note[4]
            next_state next_state State.chord.note1 = DiatonicScale.to_note[6]
            next_state next_state next_state State.chord.note1 = DiatonicScale.to_note[4]
        }
        or
        {
            State.chord.note1 = DiatonicScale.to_note[1]
            next_state State.chord.note1 = DiatonicScale.to_note[6]
            next_state next_state State.chord.note1 = DiatonicScale.to_note[5]
            next_state next_state next_state State.chord.note1 = DiatonicScale.to_note[1]
        }
    }
}

pred relaxed_pop {
  // Core pop chords (I, IV, V, vi) must appear at least once, but others are allowed
  eventually State.chord.note1 = DiatonicScale.to_note[1]
  eventually State.chord.note1 = DiatonicScale.to_note[4]
  eventually State.chord.note1 = DiatonicScale.to_note[5]
  eventually State.chord.note1 = DiatonicScale.to_note[6]
}

pred relaxed_jazz {
  // There exists a point where ii or IV occurs, then later V, then later I
  eventually {
    (State.chord.note1 = DiatonicScale.to_note[2] or State.chord.note1 = DiatonicScale.to_note[4])
    and eventually {
      State.chord.note1 = DiatonicScale.to_note[5]
      and eventually (State.chord.note1 = DiatonicScale.to_note[1])
    }
  }
}


// I want to write a song but idk what chords to play, forge help me out
pop: run {
    wellformed_notes
    wellformed_fretboard
    wellformed_progression
    wellformed_diatonic
    diatonic_proression

    pop_progression
} for 5 Int, 1 Chord, 1 Shape

// Can a progression satisfy both common_hiphop_progression and pop_progression?
relaxed_blues_and_jazz:run {
    wellformed_notes
    wellformed_fretboard
    wellformed_progression
    wellformed_diatonic
    diatonic_proression

    common_hiphop_progression
    pop_progression
} for 5 Int, 1 Chord, 1 Shape

// how about relaxed_pop and relaxed_jazz?
relaxed_pop_and_blues: run {
    wellformed_notes
    wellformed_fretboard
    wellformed_progression
    wellformed_diatonic
    diatonic_proression

    relaxed_pop
    relaxed_jazz
} for 5 Int, 1 Chord, 1 Shape