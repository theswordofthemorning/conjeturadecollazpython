import CodexBIntervaloProhibido
import CodexBVisitaUniforme

/- Codex B · Para cambiar de rama después de la V, una rama menor
   tendría que pasar dos pasos antes por un intervalo prohibido. -/
namespace CodexBSinDesvio
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBCuatroViajeros (origen)
open CodexBPorEncimaDeLaCima (ancho)
open CodexBIntervaloProhibido (vacio)
open RelojPar (banda)
attribute [local irreducible] T iterar peso
variable {i j d p z y n k m a b v c s h x : ℕ}
set_option maxHeartbeats 2600000

theorem dos (z : ℕ) : 4*iterar 2 z<3^peso 2 z*(z+1) := by
  have e := RelojPar.altos 2 z
  have := Cota.tope 2 z
  rcases (by omega : peso 2 z=0 ∨ peso 2 z=1 ∨ peso 2 z=2) with g|g|g <;>
    rw [g] at e ⊢ <;> omega

theorem borde (t : 7≤m) (q : y<2^m*c) (l : m-1≤p) :
    iterar n y≠3^p*c := by
  intro e
  have r : 3∣iterar n y := by rw [e];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have f := CodexBVisitaUniforme.sin_impar (Nat.dvd_iff_mod_eq_zero.mp r)
  have g := (CodexBTrazo.nulo n).mp (show CodexBTrazo.Trazo n 0 y (3^p*c) from ⟨e,f⟩)
  have u := ancho t
  have w := (Nat.mul_le_mul_right c (le_trans (by omega : 2^m≤3^(m-1))
    (Nat.pow_le_pow_right (by decide : 0<3) l))).trans
      (Nat.le_mul_of_pos_left _ (by positivity : 0<2^n))
  omega

theorem fuera (t : 7≤m) (e : origen b v+1=2^m*c) (q : y<origen b v)
    (g : 0<h) (w : peso (n+2) y≤m+h+b)
    (u : 3^(m+h)*c<4*iterar (n+2) y)
    (l : 4*iterar (n+2) y<3^(m+h)*c+3^(h+1)) : False := by
  let z := iterar n y
  let r := peso 2 z
  have r₀ : r≤2 := Cota.tope _ _
  obtain ⟨p,o⟩ := Nat.exists_eq_add_of_le (by omega : r≤m+h)
  have p₀ : m-1≤p := by omega
  rw [Cota.sumaPeso] at w
  change peso n y+r≤m+h+b at w
  rw [o,pow_add,mul_assoc,sumar] at l u
  have a₁ : 3^p*c<z+1 := Nat.lt_of_mul_lt_mul_left (u.trans (dos z))
  have a₂ := borde t (by omega : y<2^m*c) (n:=n) p₀
  change z≠3^p*c at a₂
  obtain ⟨a,A⟩ := Nat.exists_eq_add_of_le (by omega : 3^p*c≤z)
  have U : 0<a := by omega
  have a₃ : 3^r*z<3^r*(3^p*c)+3^(h+1) := (BasesPadres.cota 2 z).trans_lt l
  rw [A,mul_add] at a₃
  have a₄ : 3^r*a<3^(h+1) := by omega
  have a₅ : 3^(m-1)*a≤3^p := by
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0<3^r)
    rw [mul_left_comm,←pow_add 3 r p,←o,show m+h=(m-1)+(h+1) by omega,pow_add]
    exact Nat.mul_le_mul_left _ a₄.le
  rw [add_comm] at A
  exact vacio t e q (by omega : peso n y≤p+b) A U a₅

theorem corta (g : 0<h) : 4*2^h<3^(h+1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
  rw [show i.succ+1 = i+2 by omega,pow_succ,pow_add]
  have u := Nat.pow_le_pow_left (by decide : 2≤3) i
  have v : 0<2^i := by positivity
  omega

theorem sin_desvio (t : 7≤m) (e : origen b v+1=2^m*c) (q : y<origen b v)
    (g : 0<h) (E : 4*s+1=3^m*c) (w : peso n y≤m+h+b)
    (f : banda h s (iterar n y)) : False := by
  have H : 3^h*(3^m*c)=3^(m+h)*c := by rw [←mul_assoc,←pow_add,add_comm h]
  have P : 4*(3^h*(s+1))=3^(m+h)*c+3^(h+1) := by
    rw [←H,←E,pow_succ];ring
  have D := corta g
  unfold banda at f
  have u : 3^(m+h)*c<4*iterar n y := by omega
  have l : 4*iterar n y<3^(m+h)*c+3^(h+1) := by omega
  have J : 2≤n := by
    by_contra! L
    have a := ancho t
    have A := Nat.pow_le_pow_right (by decide : 0<3) (by omega : m-1+1≤m+h)
    rw [pow_succ] at A
    have F := Nat.mul_le_mul_right c (by omega : 10*2^m≤3^(m+h))
    rw [mul_assoc] at F
    rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;>
      simp only [iterar,T] at u <;> first | omega | (split_ifs at u <;> omega)
  obtain ⟨k,B⟩ := Nat.exists_eq_add_of_le J
  rw [add_comm] at B
  rw [B] at u l w
  exact fuera t e q g w u l

end CodexBSinDesvio
#print axioms CodexBSinDesvio.dos
#print axioms CodexBSinDesvio.borde
#print axioms CodexBSinDesvio.fuera
#print axioms CodexBSinDesvio.sin_desvio
