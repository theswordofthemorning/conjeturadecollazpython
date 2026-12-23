import CodexBSumaMitad

/- Codex B · Para cada origen suficientemente alto fuera de un único
   conjunto de suma armónica finita, filas completas de socios a todas
   las escalas diádicas hasta el nivel indicado. M y L son arbitrarios
   fijos. Este módulo no usa la ley de densidad de Banthia. -/
namespace CodexBMitades
open Salidas Reinicios CodexBTrazo CodexBMismaParteAlta CodexBExcepcionesMitad
open CodexBCasillasMitad CodexBSumaMitad CodexBBandaPeso IgualdadIdentitaria
variable {M L x y j n : ℕ}

def Socio (x j y : ℕ) :=
  let d := D (nivel x)
  Trazo (d-j) (peso d x) y (iterar d x) ∧
  x/2^d=(2^j*y)/2^d ∧ Cerca d j x y ∧ Identicos x y ∧ (0<j → y<x)

def Lista (M L x : ℕ) :=
  ∀ j≤nivel x, ∃ t>0, ∀ i≤L, ∀ r<M, Socio x j (r+M*(t+i))

theorem grande (p : 28≤n) (h : 2^(2^n)≤x) : 2^D (nivel x)≤x := by
  have e := Nat.le_log_of_pow_le (by decide : 1<2) h
  have b := Nat.le_log_of_pow_le (by decide : 1<2) e
  have l : D (nivel x)≤Nat.log 2 x :=
    (longitud (p.trans b)).trans (Nat.pow_log_le_self 2 (Nat.ne_of_gt ((show 0<(2:ℕ)^n by positivity).trans_le e)))
  exact (Nat.pow_le_pow_right (by decide : 0<2) l).trans
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt ((show 0<(2:ℕ)^(2^n) by positivity).trans_le h)))

theorem entrega (k : 0<M) (L : ℕ) :
    ∃ B, 2≤B ∧ ∀ x≥B, ¬Falta x → Lista M L x := by
  obtain ⟨N,h⟩ := sube k L
  refine ⟨2^(2^(N+28)),?_,?_⟩
  · exact Nat.le_self_pow (by positivity : (2:ℕ)^(N+28)≠0) 2
  intro x v p j l
  have a := nivel_alto (N+28) v
  obtain ⟨t,o,g⟩ := division (h (nivel x) (by omega) x p) l
  refine ⟨t,o,?_⟩
  intro i s r m
  let y := r+M*(t+i)
  obtain ⟨u,c,d,f⟩ := g i s r m
  refine ⟨u,c,d,f,?_⟩
  intro w
  have z : 2*y≤2^j*y := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
  have q : 2*y<x+2^D (nivel x) := z.trans_lt d.2
  have := grande (by omega : 28≤N+28) v
  change y<x
  omega

theorem distancia (h : Socio x j y) (u : 2≤x) :
    x<2^j*y+ancho x ∧ 2^j*y<x+ancho x :=
  ⟨h.2.2.1.1.trans_le (Nat.add_le_add_left (log_cota u) _),
    h.2.2.1.2.trans_le (Nat.add_le_add_left (log_cota u) _)⟩

theorem universal :
    Summable carga ∧ ∀ M, 0<M → ∀ L, ∃ B, 2≤B ∧ ∀ x≥B, ¬Falta x → Lista M L x :=
  ⟨finita,fun _ h L=>entrega h L⟩

theorem padres (L : ℕ) : ∃ B, ∀ x≥B, ¬Falta x → ∃ t>0, ∀ i≤L, ∀ r<589824,
    let y := r+589824*(t+i)
    Identicos x y ∧ y<x ∧ x<2*y+ancho x ∧ 2*y<x+ancho x := by
  obtain ⟨B,b,f⟩ := entrega (by decide : 0<589824) L
  refine ⟨max B 4,?_⟩
  intro x h p
  obtain ⟨v,t⟩ := max_le_iff.mp h
  have a : 1≤nivel x := nivel_alto 1 t
  obtain ⟨q,l,g⟩ := f x v p 1 a
  refine ⟨q,l,?_⟩
  intro i o r u
  have z := g i o r u
  exact ⟨z.2.2.2.1,z.2.2.2.2 (by decide),by simpa only [pow_one] using distancia z (b.trans v)⟩

end CodexBMitades
#print axioms CodexBMitades.grande
#print axioms CodexBMitades.entrega
#print axioms CodexBMitades.distancia
#print axioms CodexBMitades.universal
#print axioms CodexBMitades.padres
