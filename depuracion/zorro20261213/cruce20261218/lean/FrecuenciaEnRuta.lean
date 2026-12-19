import LotesEnRuta
import CamaleonasEnRuta
import BordesCopias

/-!
  Conteo de todas las posiciones, incluso las que leen el final del
  bloque siguiente. Al hacer el test local se descartan a lo sumo d−1
  de ellas, de ahí el margen adicional.
-/
namespace Baile.Ruta
open Finset CollatzLocal CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide
open CollatzLocal.Power CollatzLocal.Curve Ritmo Auditoria Salidas
open scoped Classical
noncomputable section
variable {a b c d e i j k m n r s t w x y z h H : ℕ} {ε u v : ℝ} {S : Finset ℕ}

variable {f : ℕ → ℝ} {P : ℕ → Prop}

def suma (f : ℕ → ℝ) (x n : ℕ) := ∑ i∈range n, f (iterar i x)

theorem suma_corta (hf : Centrada d f) (x n : ℕ) :
    |suma f x n| ≤ n := by
  apply (abs_sum_le_sum_abs ..).trans
  simpa using (sum_le_sum (s:=range n) (fun i _ => hf.2.2 (iterar i x)))

theorem suma_junta (f : ℕ → ℝ) (x a n : ℕ) :
    suma f x (a+n) = suma f x a+suma f (advance x a) n := by
  simp only [suma,sum_range_add,tirada,RelojesLibres.recorrido]

def grupos (d : ℕ) (f : ℕ → ℝ) (h n x : ℕ) :=
  ∃ i∈range d, salta f d h n (n-i) (iterar (min n i) x)

theorem grupos_ley (hf : Centrada d f) (h n : ℕ) :
    Ley n (grupos d f h n) (2*d/2^(16*h)) := by
  have he (i : ℕ) (_hi : i∈range d) :
      Ley n (fun x => salta f d h n (n-i) (iterar (min n i) x)) (2/2^(16*h)) :=
    (lotes_dos hf ((Nat.div_le_self _ _).trans (Nat.sub_le n i)) h).mueve (by omega)
  apply (Baile.union (range d) he).sube
  rw [card_range]
  exact le_of_eq (by ring)

theorem grupos_error (hf : Centrada d f) (hd : 0<d) (hn : 0<n)
    (hs : ¬grupos d f h n x) :
    |suma f x n| ≤ d*(9*radio h n) := by
  have hh (i : ℕ) (hi : i∈range d) :
      |lotes d f ((n-i)/d) (iterar (min n i) x)| ≤ 8*radio h n :=
    le_of_not_gt (fun u => hs ⟨i,hi,u⟩)
  let j := n-(d-1)
  have he : |suma f x j| ≤ d*(8*radio h n) := by
    rw [suma,suma_lotes hd]
    refine (abs_sum_le_sum_abs ..).trans ?_
    simpa only [sum_const,card_range,nsmul_eq_mul] using (sum_le_sum hh)
  have hc : (n:ℝ)-j ≤ d := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n≤d+j by unfold j;omega)
  have hj : j≤n := Nat.sub_le ..
  have hw := suma_corta hf (advance x j) (n-j)
  rw [Nat.cast_sub hj] at hw
  have ht := suma_junta f x j (n-j)
  rw [Nat.add_sub_of_le hj] at ht
  rw [ht]
  apply (abs_add_le ..).trans
  linarith only [he,hc,hw,mul_le_mul_of_nonneg_left (radio_uno h hn)
    (Nat.cast_nonneg (α:=ℝ) d)]

def porCifra (hd : 0<d) (hf : Centrada d f) : Medida where
  valor x n := |suma f x n|/d
  acotada x n := by
    have hp : (1:ℝ)≤d := by exact_mod_cast hd
    apply (div_le_self (abs_nonneg _) hp).trans
    linarith only [suma_corta hf x n,Nat.cast_nonneg (α:=ℝ) n]
  une x a n := by
    rw [suma_junta,←add_div]
    exact div_le_div_of_nonneg_right (abs_add_le ..) (Nat.cast_nonneg _)

theorem porCifra_ensayo (hd : 0<d) (hf : Centrada d f) :
    (porCifra hd hf).Ensayo (2*d) := by
  apply uniforme (by positivity) (grupos d f) (fun h n _ => grupos_ley hf h n)
  intro h n x hn he
  by_contra hs
  have hu := grupos_error hf hd hn hs
  exact (not_le.mpr he) ((div_le_iff₀ (by positivity : (0:ℝ)<d)).mpr
    (by rwa [mul_comm (9*_)]))

def Estadistica (P : ℕ → Prop) (d x : ℕ) :=
  ∀ a n, EnCurso x (a+n) →
    |(#(puntos P n (iterar a x)):ℝ)-n*Baile.tasa P d| ≤ d*ancho x n

theorem estadistica (hd : 0<d) (hp : ∀ i x, P (2^d*i+x) ↔ P x) :
    Summable (costeQ (fun x => ¬Estadistica P d x)) := by
  refine suma_subconjunto ?_ (porCifra_ensayo hd (centro hp)).serie
  intro x hn hu
  apply hn
  intro a n he
  have hm := hu a n (fun i hi => by rw [RelojesLibres.recorrido];exact he i hi)
  change |suma (desvio P d) (advance x a) n|/d ≤ ancho x n at hm
  rw [RelojesLibres.recorrido,div_le_iff₀ (by positivity : (0:ℝ)<d),mul_comm (ancho x n)] at hm
  simpa only [suma,desvio,marca,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_boole,puntos] using hm

theorem ancho_mono (x : ℕ) (hn : j≤n) : ancho x j ≤ ancho x n := by
  unfold ancho radio
  gcongr

theorem Estadistica.terminadas (hs : Estadistica P d x) (he : EnCurso x (a+n)) :
    |(#(puntos P (n-(d-1)) (iterar a x)):ℝ)-n*Baile.tasa P d| ≤ d*ancho x n+((d-1:ℕ):ℝ) := by
  let j := n-(d-1)
  have hj : j≤n := Nat.sub_le ..
  have hh := hs a j (fun i hi => he i (by omega))
  have hb : (n:ℝ)-j ≤ ((d-1:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n≤d-1+j by unfold j;omega)
  have hu := mul_le_of_le_one_right (sub_nonneg.mpr (Nat.cast_le.mpr hj : (j:ℝ)≤n))
    (cotas_tasa P d).2
  have hv := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ)≤n) (cotas_tasa P d).1
  have hw := mul_le_mul_of_nonneg_left (ancho_mono x hj) (Nat.cast_nonneg (α:=ℝ) d)
  change |(#(puntos P j (iterar a x)):ℝ)-n*Baile.tasa P d| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,hb,hu,hv,hw,Nat.cast_nonneg (α:=ℝ) (d-1)]

theorem cubiertas (hd : 0<d) (hs : Estadistica (Solape.cubierta d) (2*d-1) x)
    (he : EnCurso x (a+n)) :
    |(#(Solape.unionReal d n (iterar a x)):ℝ)-n*Baile.tasa (Solape.cubierta d) (2*d-1)| ≤
      ((2*d-1:ℕ):ℝ)*ancho x n+2*((d-1:ℕ):ℝ) := by
  let D := 2*d-1
  let j := n-(D-1)
  have hj : j≤n := Nat.sub_le ..
  have hh := hs a j (fun i hi => he i (by omega))
  let p := Baile.tasa (Solape.cubierta d) D
  let r := Solape.puestos d n (iterar a x)
  let s := Solape.unionReal d n (iterar a x)
  change |(#r:ℝ)-j*p| ≤ D*ancho x j at hh
  have hb : (n:ℝ)-j ≤ 2*((d-1:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n≤2*(d-1)+j by unfold j D;omega)
  have hu := mul_le_of_le_one_right (sub_nonneg.mpr (Nat.cast_le.mpr hj : (j:ℝ)≤n))
    (show p≤1 from (cotas_tasa ..).2)
  have hv := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ)≤n)
    (show 0≤p from (cotas_tasa ..).1)
  have hw := mul_le_mul_of_nonneg_left (ancho_mono x hj) (Nat.cast_nonneg (α:=ℝ) D)
  obtain ⟨ha,ht⟩ := Solape.bordes hd n (iterar a x)
  have hr : (#r:ℝ)≤#s := by exact_mod_cast ha
  have hy : (#s:ℝ)≤#r+2*((d-1:ℕ):ℝ) := by exact_mod_cast ht
  change |(#s:ℝ)-n*p| ≤ D*ancho x n+2*((d-1:ℕ):ℝ)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,hb,hu,hv,hw,hr,hy]

#print axioms suma_corta
#print axioms suma_junta
#print axioms grupos_ley
#print axioms grupos_error
#print axioms porCifra_ensayo
#print axioms estadistica
#print axioms ancho_mono
#print axioms Estadistica.terminadas
#print axioms cubiertas
end
end Baile.Ruta
