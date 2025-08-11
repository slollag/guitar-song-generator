# Guitar Song Generator

## Getting Started

Follow these steps to download and run the project:

### 1. Download Forge
- https://github.com/tnelson/Forge

### 2. Open Project in IDE
- Open `progression.frg`

### 3. Run the Forge Program
- Click the green play button in the top right corner
- This will launch the Sterling interface in your browser

### 4. Generate a Progression
- In the **Commands** tab, select a command (e.g., `pop`)
- Click **Run**

### 5. View Guitar Tablature
- Go to the **Script** tab
- Click **Run** on the visualization script
- The generated guitar tablature will be displayed

## Project Objective
Trying to simulate a guitar music model that can be used to successfully simulate different musical genres. This includes modeling the fretboard, what a major chord and minor chord are, and variety of chord rules for different music genres.

Project is mainly divided into two parts. The first part is to build a guitar chord fingering system, which uses formal methods to describe and verify the shape, chord tone, and diatonic scale structure of the guitar. By implementing this system, we ensure that the chord fingering follows music theory and playing habits (such as string continuity, fingering span restrictions, chord tone matching, etc.). The second part is to define a variety of chord rules based on the chord system according to different music styles to ensure that the chord progression of a specific style meets the requirements of music theory.

## Model Design and Visualization
Designed the model to output a frets function that pairs a string, so 1-6 on a guitar, to what fret that string should be played on to model a chord. An instance produced by sterling is a bit complicated and messy, but going to the tabled data and then the "frets" table will show the string to fret pairs for each shape. And you can find the chord it is modeling under the "note1" table for the root note. With multiple shapes/chords, shape0 should correspond to chord0 and so on.

Have a simple run statement to show a model of any major chord, and then a statement to show how the model could be used to find shapes to play a song.

## Signatures and Predicates
There are sigs representing each note, the fretboard, with pfuncs for each strings Notes, chords with three notes, and shapes with the frets pfunc. These are helpful for abstracting components, where notes are used to build the fretboard and chords, and shapes correspond to chords. 

There are preds to constrain a wellformed fretboard, if a chord should be a major or minor chord, and the big one to correspond a shape to a chord.

## Song Instance
An instance of how model is a sequence of chord progression from a guitar play. The custom visualization shows each chord, notes for the chord, and shapes to play on guitar where X represents not playing the string, 0 means empty string played, and other numbers mapping to specific frets.