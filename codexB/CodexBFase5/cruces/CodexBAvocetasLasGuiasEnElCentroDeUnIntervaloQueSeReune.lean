import CodexBAvocetasUnSoloRestoDeUnaCasillaDecideElPlazoRival
import CodexBAvocetasGaoReuneTodaUnaFranjaDeCadaProgresion

/- Codex B · R2086 · Avocetas. Dentro de cada casilla compatible hay progresiones enteras de guías prolongadas que se reúnen a la vez con todos los vecinos de un radio prescrito. -/
namespace CodexBAvocetasLasGuiasEnElCentroDeUnIntervaloQueSeReune
open Salidas (iterar)
open CodexBAvocetasUnaClaseBinariaYTernariaEnLaMismaColumna (Dos paso desplaza divide)
open CodexBAvocetasUnaCasillaFijaDelPadreOchentaYNueveMilOchentaYTres (recorta)
open CodexBAvocetasDosGuiasYUnRestoAjenoAlDosYAlTres (refina)
open CodexBAvocetasGaoReuneTodaUnaFranjaDeCadaProgresion (Grupo grupo)
variable {a D L m : ℕ}

def Centro (n R K : ℕ) : Prop :=
  R<n ∧ ∀x,n-R≤x → x≤n+R → iterar K x=iterar K n

theorem centra {n R K : ℕ} (v : R<n) (g : Grupo (n-R) (2*R) K) :
    Centro n R K := by
  refine ⟨v,fun x l h=>?_⟩
  have u := g (x-(n-R)) (by omega)
  have w := g R (by omega)
  rw [Nat.add_sub_of_le l] at u
  rw [Nat.sub_add_cancel v.le] at w
  exact u.trans w.symm

theorem vecindad (ha : Dos D L a) (p : 0<m) (h : Nat.Coprime 6 m)
    (d l z B R : ℕ) :
    ∃x s K : ℕ,0<s ∧ ∀t : ℕ,
      let n := x+s*t
      B<n ∧ Dos d l n ∧ n≡z [MOD m] ∧ (∃j,n=a+paso D L*j) ∧ Centro n R K := by
  let u := max d D
  let v := max l L
  obtain ⟨n,b,c,g,_⟩ := refina ha u v z (max B (max R a)) p h
  let S := paso u v*m
  have f : 0<S := by unfold S paso; positivity
  obtain ⟨i,j,K,pj,q⟩ := grupo f (n-R) (2*R)
  refine ⟨n+S*i,S*j,K,Nat.mul_pos f pj,fun t=>?_⟩
  dsimp only
  rw [show n+S*i+S*j*t=n+S*(i+j*t) by ring]
  have big : max B (max R a)<n+S*(i+j*t) := b.trans_le (Nat.le_add_right ..)
  have w : Dos u v (n+S*(i+j*t)) := by
    unfold S
    rw [mul_assoc]
    exact desplaza c _
  have r := (le_max_left R a).trans_lt ((le_max_right ..).trans_lt b)
  refine ⟨(le_max_left ..).trans_lt big,recorta w (le_max_left ..) (le_max_left ..),?_,?_,?_⟩
  · unfold S
    rw [mul_comm (paso u v),mul_assoc]
    exact (show n+m*(paso u v*(i+j*t))≡n [MOD m] by simp [Nat.ModEq]).trans g
  · have va : a≤n+S*(i+j*t) := (le_max_right R a).trans ((le_max_right ..).trans big.le)
    obtain ⟨k,ek⟩ := divide ha (recorta w (le_max_right ..) (le_max_right ..)) va
    exact ⟨k,by rw [←ek,Nat.add_sub_of_le va]⟩
  · apply centra (r.trans_le (Nat.le_add_right ..))
    rw [show n+S*(i+j*t)-R=n-R+S*(i+j*t) by omega]
    exact q t

end CodexBAvocetasLasGuiasEnElCentroDeUnIntervaloQueSeReune
#print axioms CodexBAvocetasLasGuiasEnElCentroDeUnIntervaloQueSeReune.centra
#print axioms CodexBAvocetasLasGuiasEnElCentroDeUnIntervaloQueSeReune.vecindad
