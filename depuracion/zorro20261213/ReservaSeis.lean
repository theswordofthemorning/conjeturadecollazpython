/- Reserva mínima. Se comprueban las subdivisiones de las 24 filas por
   la última candidata y por las cinco ramas de la rotación inversa. -/
import TablaPatron
namespace Franjas.Patron
open Costes
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

structure Paso where
  banda : Ventana
  valor : Nat

def inicios : List Paso :=
  [⟨tramo 7 1 1 2187 2048, 4⟩, ⟨tramo 10 2187 2048 9 8, 6⟩,
   ⟨tramo 2 9 8 81 64, 1⟩, ⟨tramo 5 81 64 729 512, 3⟩,
   ⟨tramo 8 729 512 3 2, 5⟩]

def reservas : List Paso :=
  [⟨tramo 4 1 1 2195382771 2147483648, 34⟩,
   ⟨tramo 6 2195382771 2147483648 282429536481 274877906944, 53⟩,
   ⟨tramo 5 282429536481 274877906944 17 16, 45⟩,
   ⟨tramo 1 17 16 2187 2048, 7⟩,
   ⟨tramo 1 2187 2048 9 8, 10⟩,
   ⟨tramo 2 9 8 153 128, 10⟩,
   ⟨tramo 4 153 128 19683 16384, 29⟩,
   ⟨tramo 3 19683 16384 334611 262144, 21⟩,
   ⟨tramo 5 334611 262144 43046721 33554432, 40⟩,
   ⟨tramo 4 43046721 33554432 177147 131072, 32⟩,
   ⟨tramo 3 177147 131072 2228224 1594323, 24⟩,
   ⟨tramo 1 2228224 1594323 729 512, 5⟩,
   ⟨tramo 1 729 512 262144 177147, 8⟩,
   ⟨tramo 4 262144 177147 3 2, 35⟩]

def coincide (l h k d : Nat) : Bool :=
  k≤6 && d≤53 && reservas.any fun t =>
    t.banda.l≤l && h≤t.banda.h && k==t.banda.d && d==t.valor

-- r pasos y a incrementos de peso desde la candidata examinada hasta i.
def examinar (v : Fila) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, l, h, _, _ => h≤l
  | n+1, l, h, r, a =>
    let j := 4-n
    if h≤l then true
    else if j<2 && v.extras[j+1]? == some 0 then coincide l h (j+1) r
    else
      let w := escala*3^a/2^r
      let b := 51*w/32
      let c := 6561*w/4096
      let sirve := (List.range 3).any fun t => t≤j && v.extras[3+t]? == some 0
      (r+12≤90) &&
        (if l≥b then true else if sirve then coincide l (min h b) (j+2) (r+8)
          else examinar v n l (min h b) (r+8) (a+5)) &&
        examinar v n (max l b) (min h c) (r+8) (a+5) &&
        examinar v n (max l c) h (r+11) (a+7)

def comprobar (v : Fila) : Bool :=
  v.extras[0]? != some 0 && inicios.all fun t =>
    examinar v 5 (max t.banda.l v.l) (min t.banda.h v.h) t.banda.d t.valor

theorem subdivisiones : filas.all comprobar := by decide +kernel

theorem caso439 :
    2195382771*2^439 < 2147483648*3^277 ∧
    274877906944*3^277 < 282429536481*2^439 ∧
    2^439 < 3^277 ∧ 16*3^277 < 17*2^439 := by decide +kernel

#print axioms subdivisiones
#print axioms caso439
end Franjas.Patron
