// Create the stage object to contain our scene
const stage = new Stage()
// Give ourselves enough vertical space. If visualization gets 
// truncated, change this! You can also adjust style.width.
document.getElementById('svg-container').style.height = '1100%'

/////////////////////////////////////////////////////////////////////
// Handle all states
/////////////////////////////////////////////////////////////////////

// Create a grid object that contains one cell per state
//    `instances` is an array that contains the states
const stateGridConfig = {
    grid_location :{
        x:10,
        y:10
    },
    cell_size:{
        x_size:350,
        y_size:600
    },
    grid_dimensions:{
        y_size: instances.length,
        x_size:2
    }
  }

const statesGrid = new Grid(stateGridConfig)

// For every instance, place a visualization in the proper grid location
instances.forEach( (inst, idx) => {    
    // const lb = idx == loopBack ? " (loopback)" : ""    
    statesGrid.add({x:0, y:idx}, new TextBox({text:`Chord ${idx}`,coords:{x:0,y:0},color:'black',fontSize:16}))
    statesGrid.add({x:1, y:idx}, visualizeState(inst, idx))    
})

// Create a grid object that contains one cell per state
//    `instances` is an array that contains the states
function visualizeState(inst, idx) {
    const chordSig = inst.signature('Chord');
    const shapeSig = inst.signature('Shape');
    const thisChord = chordSig.atoms();
    const thisShape = shapeSig.atoms();
    
    const group = new Grid({
        grid_location: {x:10, y:10},
        cell_size: {x_size:300, y_size:120},
        grid_dimensions: {y_size: 4, x_size:1}
    });

    // Chord info (top rows)
    thisChord.forEach((chord, chordIdx) => {
        const note1 = String(inst.field('note1').tuples().find(t => t.atoms()[0] === chord)?.atoms()[1] || "?");
        const note2 = String(inst.field('note2').tuples().find(t => t.atoms()[0] === chord)?.atoms()[1] || "?");
        const note3 = String(inst.field('note3').tuples().find(t => t.atoms()[0] === chord)?.atoms()[1] || "?");
        
        group.add({x:0, y:0}, new TextBox({
            text: `${String(chord).slice(1, -2)}: ${note1.slice(1,-2)}`,
            coords: {x:0, y:0},
            color: 'black',
            fontSize:16
        }));
        
        group.add({x:0, y:1}, new TextBox({
            text: `Notes: ${note1.slice(1,-2)}, ${note2.slice(1,-2)}, ${note3.slice(1,-2)}`,
            coords: {x:0, y:0},
            color: 'black',
            fontSize:16
        }));
    });

    // Shape array
    thisShape.forEach((shape, shapeIdx) => {
        // Get frets for this specific shape
        const allFrets = inst.field('fret_shape').tuples()
            .filter(t => t.atoms()[0] === shape)
            .reduce((acc, t) => {
                const stringNum = parseInt(t.atoms()[1].toString());
                acc[stringNum] = t.atoms()[2].toString(); // Store fret position
                return acc;
            }, {});

        // Create display for all 6 strings (S0-S5)
        const fretDisplay = [];
        for (let i = 1; i < 7; i++) {
            const fret = allFrets[i] !== undefined ? allFrets[i] : "X";
            fretDisplay.push(`${fret}`);
        }

        // Clean shape name (remove $ and quotes)
        const cleanShapeName = String(shape).slice(1, -2); 
        
        // Add to visualization grid
        group.add({x: 0, y: 2}, new TextBox({  // +2 to leave space for headers
            text: `${cleanShapeName}: ${fretDisplay}`,
            coords: {x: 0, y: 0},
            color: 'black',
            fontSize: 16
        }));
    });

    // Shape info and fretboard (bottom row)
    thisShape.forEach((shape, shapeIdx) => {
        const frets = inst.field('fret_shape').tuples()
            .filter(t => t.atoms()[0] === shape)
            .reduce((acc, t) => {
                const stringNum = parseInt(t.atoms()[1]?.toString() || "0");
                const fretNum = parseInt(t.atoms()[2]?.toString() || "0");
                if (!isNaN(stringNum)) {
                    acc[stringNum] = fretNum;
                }
                return acc;
            }, {});

        const fretboard = new Grid({
            grid_location: {x:10, y:0},
            cell_size: {x_size:40, y_size:15},
            grid_dimensions: {y_size:5, x_size:6}
        });

        const hidden_fretboard = new Grid({
            grid_location: {x:10, y:0},
            cell_size: {x_size:40, y_size:15},
            grid_dimensions: {y_size:6, x_size:6}
        });

        hidden_fretboard.hide_grid_lines()

        // Draw frets and strings
        for (let string = 0; string < 6; string++) {
            for (let fret = 0; fret < 6; fret++) {

                const currentFret = frets[string+1] ?? -1;
                if (currentFret === fret) {
                    hidden_fretboard.add({x:fret, y:string}, new Circle({
                        coords: {x:20, y:30},
                        radius: 7,
                        fill: fret === 0 ? 'transparent' : '#4a8',
                        stroke: 'black',
                        strokeWidth: 1
                    }));
                }
            }
        }

        group.add({x:0, y:3}, fretboard);
        group.add({x:0, y:3}, hidden_fretboard);
    });

    return group;
}


// Finally, add the grid to the stage and render it:
stage.add(statesGrid)
stage.render(svg, document)