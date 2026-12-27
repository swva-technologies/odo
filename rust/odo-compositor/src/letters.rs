// SPDX-License-Identifier: MIT
//! The characters that a window's name can have.
//!
//! Each is five pixels wide and eight high, with a column between two.  A name is what tells two
//! windows apart, so no two characters are alike: `0` has a stroke, `1` a flag and a foot, `I`
//! two feet and `l` a tail.

/// The pixels of a character and the space after it.
pub(crate) const WIDTH: usize = 6;
/// Its lines.
pub(crate) const HEIGHT: usize = 8;

/// Characters that follow each other in ASCII, side by side.
struct Strip {
    first: u8,
    count: usize,
    lines: [&'static [u8]; HEIGHT],
}

const HYPHEN: Strip = Strip {
    first: b'-',
    count: 1,
    lines: [
        b"      ", b"      ", b"      ", b"##### ", b"      ", b"      ", b"      ", b"      ",
    ],
};

#[rustfmt::skip]
const DIGITS: Strip = Strip {
    first: b'0',
    count: 10,
    lines: [
        b" ###    #    ###  #####    #  #####   ##  #####  ###   ###  ",
        b"#   #  ##   #   #    #    ##  #      #        # #   # #   # ",
        b"#  ## # #       #   #    # #  #     #        #  #   # #   # ",
        b"# # #   #      #     #  #  #  ####  ####    #    ###   #### ",
        b"##  #   #     #       # #####     # #   #  #    #   #     # ",
        b"#   #   #    #    #   #    #  #   # #   #  #    #   #    #  ",
        b" ###  ##### #####  ###     #   ###   ###   #     ###   ##   ",
        b"                                                            ",
    ],
};

#[rustfmt::skip]
const CAPITALS: Strip = Strip {
    first: b'A',
    count: 26,
    lines: [
        b" ###  ####   ###  ###   ##### #####  ###  #   # #####   ### #   # #     #   # #   #  ###  ####   ###  ####   #### ##### #   # #   # #   # #   # #   # ##### ",
        b"#   # #   # #   # #  #  #     #     #   # #   #   #      #  #  #  #     ## ## ##  # #   # #   # #   # #   # #       #   #   # #   # #   # #   # #   #     # ",
        b"#   # #   # #     #   # #     #     #     #   #   #      #  # #   #     # # # # # # #   # #   # #   # #   # #       #   #   # #   # #   #  # #   # #     #  ",
        b"##### ####  #     #   # ####  ####  # ### #####   #      #  ##    #     # # # #  ## #   # ####  #   # ####   ###    #   #   # #   # # # #   #     #     #   ",
        b"#   # #   # #     #   # #     #     #   # #   #   #      #  # #   #     #   # #   # #   # #     # # # # #       #   #   #   # #   # # # #  # #    #    #    ",
        b"#   # #   # #   # #  #  #     #     #   # #   #   #   #  #  #  #  #     #   # #   # #   # #     #  #  #  #      #   #   #   #  # #  ## ## #   #   #   #     ",
        b"#   # ####   ###  ###   ##### #      ###  #   # #####  ##   #   # ##### #   # #   #  ###  #      ## # #   # ####    #    ###    #   #   # #   #   #   ##### ",
        b"                                                                                                                                                            ",
    ],
};

#[rustfmt::skip]
const SMALL: Strip = Strip {
    first: b'a',
    count: 26,
    lines: [
        b"      #               #         ##        #       #      #  #      ##                                               #                                       ",
        b"      #               #        #          #                 #       #                                               #                                       ",
        b" ###  ####   ####  ####  ###  ####   #### ####   ##     ##  #  #    #   ## #  # ##   ###  ####   #### # ##   #### ##### #   # #   # #   # #   # #   # ##### ",
        b"    # #   # #     #   # #   #  #    #   # #   #   #      #  # #     #   # # # ##  # #   # #   # #   # ##  # #       #   #   # #   # #   #  # #  #   #    #  ",
        b" #### #   # #     #   # #####  #    #   # #   #   #      #  ##      #   # # # #   # #   # #   # #   # #      ###    #   #   # #   # # # #   #   #   #   #   ",
        b"#   # #   # #     #   # #      #     #### #   #   #      #  # #     #   # # # #   # #   # ####   #### #         #   #   #   #  # #  # # #  # #   ####  #    ",
        b" #### ####   ####  ####  ###   #        # #   #  ###  #  #  #  #     ## # # # #   #  ###  #         # #     ####     ##  ####   #    # #  #   #     # ##### ",
        b"                                     ###               ##                                 #         #                                            ###        ",
    ],
};

/// Whether a character has the pixel in this column of this line.  A character that is in no
/// name has none.
pub(crate) fn has(character: u8, column: usize, line: usize) -> bool {
    let place = [&HYPHEN, &DIGITS, &CAPITALS, &SMALL]
        .into_iter()
        .find_map(|strip| {
            let n = usize::from(character.checked_sub(strip.first)?);
            (n < strip.count).then_some((strip, n))
        });
    let Some((strip, n)) = place else {
        return false;
    };
    let pixel = strip
        .lines
        .get(line)
        .filter(|_| column < WIDTH)
        .and_then(|line| line.get(n.checked_mul(WIDTH)?.checked_add(column)?));
    pixel == Some(&b'#')
}

#[cfg(test)]
mod tests {
    extern crate std;
    use std::vec::Vec;

    use super::{has, Strip, CAPITALS, DIGITS, HEIGHT, HYPHEN, SMALL, WIDTH};

    #[test]
    fn no_two_characters_are_alike() {
        let of = |character| {
            let mut pixels = Vec::new();
            for line in 0..HEIGHT {
                pixels.extend((0..WIDTH).map(|column| has(character, column, line)));
            }
            // The last column is the space to the next character.
            assert!(pixels.chunks(WIDTH).all(|line| !line[WIDTH - 1]));
            pixels
        };
        let names: Vec<u8> = (0..=255).filter(|c| of(*c).contains(&true)).collect();
        assert_eq!(names.len(), 63);
        assert!(names
            .iter()
            .all(|c| c.is_ascii_alphanumeric() || *c == b'-'));
        for a in &names {
            for b in names.iter().filter(|b| *b != a) {
                let differ = of(*a).iter().zip(of(*b)).filter(|(p, q)| **p != *q).count();
                assert!(differ >= 3, "{} {}", char::from(*a), char::from(*b));
            }
        }
    }

    #[test]
    fn every_line_of_a_strip_is_as_long_as_its_characters() {
        for Strip { count, lines, .. } in [HYPHEN, DIGITS, CAPITALS, SMALL] {
            assert!(lines.iter().all(|line| line.len() == count * WIDTH));
        }
    }
}
