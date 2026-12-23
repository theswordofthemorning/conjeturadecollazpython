import CodexBTresBandas
import CodexBFijo

/- Codex B · La primera fecha de x en cualquier reunión con z
   tiene el mismo orden en los tres casos. Se mantiene el mismo x
   para la cota inferior universal y el testigo de la superior. -/
namespace CodexBFechaInevitable
open Salidas Reinicios Real Filter Topology CodexBEscalaFechaPeso
open CodexBCasiEnClase CodexBUmbralEncuentro CodexBPerfilEncuentro
open CodexBMargenMinimo CodexBClaseComun
open CodexBEntrada (Repite)
noncomputable section
variable {x z : ℕ} {δ ε : ℝ}

def Barrera (z : ℕ) (δ : ℝ) (x : ℕ) :=
  ∀ i j, iterar i x=iterar j z → (2-δ)*log x≤escala*i

def Rapida (z : ℕ) (δ : ℝ) (x : ℕ) :=
  ∃ i j, iterar i x=iterar j z ∧ escala*i≤(2+δ)*log x ∧ escala*j≤δ*log x ∧
    |escala*tiempo i j-2*log x|≤δ*log x ∧
    |escala*impares x z i j-log x|≤δ*log x

theorem buena (z : ℕ) (p : 0<ε) : Casi z (Buena z ε) :=
  CodexBDensidadCero.menor (complemento (densidad z p)) (fun _ h=>h.2)

theorem rapida (z : ℕ) (p : 0<δ) : Casi z (Rapida z δ) := by
  let ε := δ/16
  have r : 0<ε := by unfold ε;positivity
  apply (buena z r).desde
  filter_upwards [(sube r).eventually (eventually_ge_atTop 928)] with n a
  intro h g
  obtain ⟨d,_,b,t,u⟩ := resuelve r a g
  have c : Clase z (iterar d n) := IgualdadIdentitaria.identicos_trans
    ((CodexBIdentidad.shortcut _ _).mpr ⟨0,d,rfl⟩) h
  obtain ⟨i,j,e,f,w⟩ := (antes b).2 c
  have v := (show (peso i (iterar d n):ℝ) ≤ i by exact_mod_cast CodexBTrazo.cota _ _).trans f
  have l := (show (peso j z:ℝ)≤j by exact_mod_cast CodexBTrazo.cota _ _).trans w
  have k : δ=16*ε := by unfold ε;ring
  refine ⟨d+i,j,by rw [sumar,e],?_,?_,?_,?_⟩
  · rw [Nat.cast_add,k]
    linarith only [a,f,(abs_le.mp t).2,mul_le_mul_of_nonneg_right corta (Nat.cast_nonneg (α:=ℝ) i)]
  · rw [k]
    linarith only [a,w,mul_le_mul_of_nonneg_right corta (Nat.cast_nonneg (α:=ℝ) j)]
  · rw [tiempo,Nat.cast_add,k,mul_assoc 16]
    exact ajuste t (Nat.cast_nonneg _) f (Nat.cast_nonneg _) w
  rw [impares,Cota.sumaPeso,Nat.cast_add,k,mul_assoc 16]
  exact ajuste u (Nat.cast_nonneg _) v (Nat.cast_nonneg _) l

theorem barrera (z : ℕ) (p : 0<δ) : Casi z (Barrera z δ) := by
  by_cases t : Repite z
  · obtain ⟨d,k,f⟩ := t
    obtain ⟨R,u⟩ := CodexBFijo.cota_orbita z f (by omega)
    have r : 0<δ/14 := by linarith
    apply (buena z r).desde
    filter_upwards [(sube r).eventually (eventually_ge_atTop 928),
      (crece z r).eventually (eventually_ge_atTop (R:ℝ))] with n a b
    intro _ h i j e
    obtain ⟨m,_,_,g,y,_⟩ := primera r a h
    have l : m ≤ i := by
      by_contra! v
      have c := b.trans (g i v)
      rw [e] at c
      exact (u j).not_ge (by exact_mod_cast c)
    have l' := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ i by exact_mod_cast l)
      CodexBEscalaFechaPeso.pos.le
    linarith only [l',(abs_le.mp y).1]
  apply (perfil z p).para
  rintro n _ ⟨d,e,a,b,_⟩ i j u
  rw [(libre t a u).1,tiempo] at b
  have l := mul_nonneg CodexBEscalaFechaPeso.pos.le (Nat.cast_nonneg (α:=ℝ) j)
  linarith only [l,(abs_le.mp b).1]

theorem ambas (z : ℕ) (p : 0<δ) : Casi z (fun x=>Barrera z δ x ∧ Rapida z δ x) :=
  (barrera z p).y (rapida z p)

end
end CodexBFechaInevitable
#print axioms CodexBFechaInevitable.rapida
#print axioms CodexBFechaInevitable.barrera
#print axioms CodexBFechaInevitable.ambas
