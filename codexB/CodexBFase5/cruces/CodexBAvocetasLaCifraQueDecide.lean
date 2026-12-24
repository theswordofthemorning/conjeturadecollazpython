import CodexBAvocetasPocasEnCadaFecha

/- Codex B · R749 · Avocetas. Una sola fecha explícita separa los dos regímenes de conteo. También equivale a pedir crecimiento exponencial en todos los niveles grandes. -/
namespace CodexBAvocetasLaCifraQueDecide
open CodexBAvocetasDelBitAlTramo (bit Plenas)
open CodexBAvocetasUnBloqueDecide (finito)
open CodexBAvocetasLasFibrasDelCatalogo (lista total)
open CodexBAvocetasConteoDeLasExcepciones (grado)
open CodexBAvocetasMuchasEnCadaFecha (demora muchas)
open CodexBAvocetasPocasEnCadaFecha (pocas)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def salto (H A D : ℕ) := 2^(D+A+H+6)
def fecha (H A D : ℕ) := H+8*salto H A D+1
def dia (g M p q : ℕ) := fecha (demora g M) (lista g M p q).card (grado g M p q)
def Exponencial (g M p q : ℕ) := ∃ H, ∀ t j, H+8*t≤j → 2^t≤total g M p q j

theorem cuadrado (k : ℕ) (l : 4≤k) : k*k≤2^k := by
  induction k,l using Nat.le_induction with
  | base => decide
  | succ k e ih =>
    rw [pow_succ]
    nlinarith

theorem supera (H A D : ℕ) : A*(fecha H A D)^D<2^salto H A D := by
  let k := D+A+H+6
  have b : H+8*2^k+1≤2^(k+4) := by
    rw [pow_add _ k 4]
    have v := Nat.lt_two_pow_self (n:=k)
    unfold k at *
    omega
  have e : A+(k+4)*D<2^k := by
    apply Nat.lt_of_lt_of_le _ (cuadrado k (by unfold k;omega))
    unfold k
    nlinarith
  calc
    _ ≤ 2^A*(2^(k+4))^D := Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left b _)
    _ = 2^(A+(k+4)*D) := by rw [pow_add _ A _,pow_mul]
    _ < 2^salto H A D := Nat.pow_lt_pow_right (by decide) e

variable {g M p q : ℕ}

theorem rebasa (b : Exponencial g M p q) : bit g M p q=true := by
  obtain ⟨H,h⟩ := b
  cases u : bit g M p q with
  | true => rfl
  | false =>
    have f := supera H (lista g M p q).card (grado g M p q)
    have v := h (salto H (lista g M p q).card (grado g M p q))
      _ (Nat.le_succ _)
    exact False.elim (f.not_ge (v.trans (pocas u _)))

theorem equivalencia (g M p q : ℕ) : Plenas g M p q ↔ Exponencial g M p q := by
  rw [←finito]
  exact ⟨fun h=>⟨demora g M,fun t _ l=>muchas h t l⟩,rebasa⟩

theorem un_conteo (g M p q : ℕ) : Plenas g M p q ↔
    (lista g M p q).card*(dia g M p q)^grado g M p q<total g M p q (dia g M p q) := by
  rw [←finito]
  constructor
  · intro h
    exact (supera _ _ _).trans_le (muchas h _ (Nat.le_succ _))
  intro h
  cases u : bit g M p q with
  | true => rfl
  | false => exact False.elim (h.not_ge (pocas u _))

end CodexBAvocetasLaCifraQueDecide
#print axioms CodexBAvocetasLaCifraQueDecide.cuadrado
#print axioms CodexBAvocetasLaCifraQueDecide.supera
#print axioms CodexBAvocetasLaCifraQueDecide.rebasa
#print axioms CodexBAvocetasLaCifraQueDecide.equivalencia
#print axioms CodexBAvocetasLaCifraQueDecide.un_conteo
