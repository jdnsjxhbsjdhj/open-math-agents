/** JSON text with every letter that Latin-1 lacks written \uXXXX: the same values once parsed, and V8 can hold the text at one byte a
 * letter (a single other letter in it makes the whole string two bytes a letter). Outside its strings JSON has no such letter. */
export const oneByteJson = (text) => text.replace(/[\u0100-\uffff]/g, (c) => `\\u${c.charCodeAt(0).toString(16).padStart(4, "0")}`);
