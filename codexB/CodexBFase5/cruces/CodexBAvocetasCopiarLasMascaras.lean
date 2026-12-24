import CodexBAvocetasQuincePasosPosibles

/- Codex B · R1162 · Avocetas. Cada marca de la máscara de una fila está antes del tamaño del paso y conserva un resto permitido. -/
namespace CodexBAvocetasCopiarLasMascaras
open Salidas (T iterar sumar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasDecision (acierta lectura tablero exacto)
attribute [local irreducible] Salidas.T Salidas.iterar
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel doble divide baja pisos resto)
variable {R : Regla}
open CodexBAvocetasElCosteDeUnaPreimagen (posible paso)
open CodexBAvocetasQuincePasosPosibles (Fila lista cabe toma)
variable {F₀ : Fila}

def banda (n : ℕ) := (1 <<< n)-1

def copia (m u : ℕ) : ℕ → ℕ
  | 0 => u
  | i+1 => let z := copia m u i
           z ||| (z <<< (m*2^i))

def par (g : ℕ) (r : Fila) :=
  let m := 3^r.a
  let h := g*(2^r.t*m)
  (h,banda h &&& copia m r.r (8+r.t))


theorem alcance (i n : ℕ) : (banda n).testBit i=true ↔ i<n := by
  simp only [banda,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem valido (u : U<2^m) (l : (copia m U n).testBit i=true) :
    U.testBit (i%m)=true := by
  induction n generalizing i with
  | zero =>
    rw [copia] at l
    have h : i<m := by
      by_contra! v
      have b := Nat.testBit_lt_two_pow (u.trans_le (Nat.pow_le_pow_right (by decide) v))
      rw [b] at l
      contradiction
    rwa [Nat.mod_eq_of_lt h]
  | succ n ih =>
    rw [copia,Nat.testBit_or,Bool.or_eq_true] at l
    rcases l with h|h
    · exact ih h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    have a := ih h.2
    have w : (i-m*2^n)%m=i%m := by
      conv => rhs;rw [←Nat.sub_add_cancel h.1,Nat.add_mul_mod_self_left]
    rwa [w] at a

theorem primero (g : ℕ) (f : Fila) : (par g f).1=g*paso f.a f.t := rfl

theorem lee (z : F₀∈lista) (l : (par g F₀).2.testBit i=true) :
    i<g*paso F₀.a F₀.t ∧ F₀.r.testBit (i%3^F₀.a)=true := by
  unfold par at l
  simp only [Nat.testBit_and,Bool.and_eq_true,alcance] at l
  exact ⟨l.1,valido (cabe z).2 l.2⟩

end CodexBAvocetasCopiarLasMascaras
#print axioms CodexBAvocetasCopiarLasMascaras.alcance
#print axioms CodexBAvocetasCopiarLasMascaras.valido
#print axioms CodexBAvocetasCopiarLasMascaras.primero
#print axioms CodexBAvocetasCopiarLasMascaras.lee
