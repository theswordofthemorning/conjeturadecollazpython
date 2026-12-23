import CodexBColaEnAmbosSentidos
import CodexBDatosEnFilas

/- Codex B · Se entregan TODOS los recorridos de la red, de todas
   las duraciones, cada uno con la observación completa del extremo.
   La operación admite composición en ambos sentidos. -/
namespace CodexBTodasLasRutas
open CodexBTextoDeUves CodexBRegistroDeUnaRuta CodexBDatosDeUnaRuta
open CodexBColaEnAmbosSentidos
open CodexBVentanaDeRutas (ancho)
open CodexBDatosEnFilas CodexBDatosPeriodicos
open Filter Topology
open CodexBPeriodicas (cuenta)
open scoped Classical
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {s : Sentido} {α : Type} {f : ℕ → α} {x n : ℕ}

abbrev Registro (α : Type) := List Pieza → α → Prop
def todas (s : Sentido) (f : ℕ → α) (x : ℕ) : Registro α :=
  fun L a=>∃ y, recorre s L x y ∧ f y=a
def hasta (s : Sentido) (n : ℕ) (f : ℕ → α) (x : ℕ) : Registro α :=
  fun L a=>largo L<n ∧ todas s f x L a

theorem corte (p : Aproximable f) (s : Sentido) (n : ℕ) :
    Aproximable (hasta s n f) := by
  let F (i : Fin n) := mira s i.val f
  let G (r : Fin n → Registro α) : Registro α :=
    fun L a=>∃ i : Fin n, r i L a
  have a := vector F (fun _=>nivel p _ _)
  have w : hasta s n f=(fun x=>G (fun i=>F i x)) := by
    funext x L b
    apply propext
    constructor
    · rintro ⟨l,h⟩
      exact ⟨⟨_,l⟩,rfl,h⟩
    rintro ⟨i,e,h⟩
    exact ⟨e.symm ▸ i.isLt,h⟩
  rw [w]
  exact aplica a G

theorem cambia (p : dif (todas s f) (hasta s n f) x) : larga s n x := by
  by_contra v
  apply p
  funext L b
  apply propext
  refine ⟨fun q=>⟨?_,q⟩,fun h=>h.2⟩
  obtain ⟨y,g,_⟩ := q
  exact lt_of_not_ge (fun t=>v ⟨L,y,t,g⟩)

theorem aproxima (h : 0<n) (s : Sentido) (f : ℕ → α) :
    Ajuste (todas s f) (hasta s n f) ((1:ℝ)/(128^n*43)) := by
  refine (eventually_ge_atTop (ancho (n+1))).mono (fun N p=>?_)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),←mul_assoc]
  have l := sube (P:=dif (todas s f) (hasta s n f)) (Q:=larga s n) (fun _=>cambia) N
  have w := (Nat.mul_le_mul_right 43 (Nat.mul_le_mul_right (128^n) l)).trans (cola h p s)
  exact_mod_cast w

theorem completa (p : Aproximable f) (s : Sentido) : Aproximable (todas s f) := by
  apply limite
  intro ε e
  obtain ⟨n,t⟩ := exists_nat_gt (1/ε)
  have b : (n:ℝ)<128^(n+1)*43 := by
    have u : n+1<128^(n+1) := Nat.lt_pow_self (by decide)
    exact_mod_cast (show n<128^(n+1)*43 by omega)
  have v : (1:ℝ)/(128^(n+1)*43)<ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ e).mp (t.trans b)
  refine ⟨_,corte p s (n+1),?_⟩
  exact (aproxima (by omega : 0<n+1) s f).mono
    (fun N l=>l.trans (mul_le_mul_of_nonneg_right v.le (Nat.cast_nonneg N)))

end CodexBTodasLasRutas
#print axioms CodexBTodasLasRutas.corte
#print axioms CodexBTodasLasRutas.aproxima
#print axioms CodexBTodasLasRutas.completa
