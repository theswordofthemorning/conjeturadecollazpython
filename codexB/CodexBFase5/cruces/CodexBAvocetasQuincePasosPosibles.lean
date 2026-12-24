import CodexBAvocetasElCosteDeUnaPreimagen

/- Codex B · R1161 · Avocetas. Se verifican en el núcleo quince tamaños de paso con sus clases de restos permitidos. Los módulos de los restos dividen a ochenta y uno. -/
namespace CodexBAvocetasQuincePasosPosibles
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}
open CodexBAvocetasElCosteDeUnaPreimagen (posible paso)

structure Fila where
  t : ℕ
  a : ℕ
  r : ℕ

def lista : List Fila := [
  ⟨2,2,310⟩,
  ⟨4,1,6⟩,
  ⟨1,3,72494374⟩,
  ⟨6,0,1⟩,
  ⟨3,2,278⟩,
  ⟨0,4,1305734413738092038071588⟩,
  ⟨5,1,6⟩,
  ⟨2,3,72492036⟩,
  ⟨7,0,1⟩,
  ⟨4,2,276⟩,
  ⟨1,4,1305734404589742705353728⟩,
  ⟨6,1,4⟩,
  ⟨3,3,68296704⟩,
  ⟨5,2,256⟩,
  ⟨2,4,1211287002857163577098240⟩]


def valida (f : Fila) : Bool :=
  decide (f.a≤4) && decide (f.r<2^(3^f.a)) &&
    (List.range (3^f.a)).all (fun i=> !f.r.testBit i || posible f.a f.t i)

set_option maxHeartbeats 1000000 in
theorem tabla : lista.all valida=true := by decide +kernel

variable {F₀ : Fila}

theorem cabe (z : F₀∈lista) : 3^F₀.a ∣ 81 ∧ F₀.r<2^(3^F₀.a) := by
  have h := List.all_eq_true.mp tabla F₀ z
  simp only [valida,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨show 3^F₀.a ∣ 3^4 from pow_dvd_pow 3 h.1.1,h.1.2⟩

theorem toma (g : Estable R) (f : Nivel R (128*2^d)) (z : F₀∈lista)
    (p : 0<x) (v : x<paso F₀.a F₀.t*2^d) (l : F₀.r.testBit (x%3^F₀.a)=true) :
    Columna R (paso F₀.a F₀.t*2^d) x := by
  apply CodexBAvocetasElCosteDeUnaPreimagen.aplica g f p v
  have h := List.all_eq_true.mp tabla F₀ z
  simp only [valida,Bool.and_eq_true] at h
  have w := List.all_eq_true.mp h.2 _
    (List.mem_range.mpr (Nat.mod_lt x (show 0<3^F₀.a by positivity)))
  simpa only [l,Bool.not_true,Bool.false_or] using w

end CodexBAvocetasQuincePasosPosibles
#print axioms CodexBAvocetasQuincePasosPosibles.tabla
#print axioms CodexBAvocetasQuincePasosPosibles.cabe
#print axioms CodexBAvocetasQuincePasosPosibles.toma
