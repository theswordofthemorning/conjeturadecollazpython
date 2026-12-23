import CodexBVisitaUniforme

/- Codex B · Cada progresión mixta de un admisible contiene otra
   donde las dos primeras derrotas toman el valor mínimo permitido. -/
namespace CodexBPrimeraDensa
open Salidas CodexBEntorno CodexBPrecioTecho CodexBPrimeraAcotada
open CodexBVisita CodexBFila CodexBVisitaUniforme CodexBRamasCaja
variable {x y a J K v : ℕ}

theorem admite (p : Admite a) (u : 0<J) (l : 0<K) (v : ℕ) :
    Admite (inicio a J K v) ∧ fecha (inicio a J K v)=fecha a := by
  have b : 2∣2^J*(3^K*v) := dvd_mul_of_dvd_left (dvd_pow_self 2 u.ne') _
  have c : 3∣2^J*(3^K*v) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 3 l.ne') v) _
  have e : inicio a J K v%3=a%3 := by unfold inicio;omega
  have h : inicio a J K v%2=a%2 := by unfold inicio;omega
  exact ⟨⟨h.trans p.1,fun g=>p.2 (e.symm.trans g)⟩,by unfold fecha;rw [e]⟩

def miembro (a J K v j : ℕ) := inicio a J K (v+3^(espera K)*j)

theorem suma (a J K v j t : ℕ) :
    miembro a J K v (j+t)=miembro a J K v j+2^J*3^(K+espera K)*t := by
  unfold miembro inicio
  rw [pow_add]
  ring

theorem subfamilia (p : Admite a) (u : 0<J) (l : 0<K) :
    ∃ v i, 0<v ∧ i≤12*(K+1)+4 ∧ ∀ j,
      let x := miembro a J K v j
      Admite x ∧ fecha x=fecha a ∧ Primera x (fecha a) ∧ Primero x (fecha a) ∧
      ∃ y, 0<y ∧ y<x ∧ iterar i y=iterar (fecha a) x := by
  obtain ⟨v,n,g,m,r⟩ := densas p u K
  refine ⟨v,espera K+n,g,by unfold espera;omega,?_⟩
  intro j
  let x := miembro a J K v j
  obtain ⟨q,w⟩ := admite p u l (v+3^(espera K)*j)
  change Admite x at q
  change fecha x=fecha a at w
  have f : Pierde x (fecha a) := by
    apply uniforme (i:=espera K+n) (by have := q.1;omega)
      ((dos J).prod (CodexBEntorno.tres (K+espera K)))
    intro t
    change ∃ y, 0<y ∧ y<miembro a J K v j+_ ∧ _
    rw [←suma]
    exact r (j+t)
  obtain ⟨y,h,k,e⟩ := r j
  have b := (CodexBRamasCaja.exacto q (i:=espera K+n) (y:=y)
    (by rw [w];exact e) h k).1
  rw [w] at b
  refine ⟨q,w,b,⟨f,?_⟩,r j⟩
  intro i o t
  rw [←w] at o
  unfold fecha at o
  split at o
  · rename_i z
    rw [show i=0 by omega] at t
    exact previo z t
  omega

end CodexBPrimeraDensa

#print axioms CodexBPrimeraDensa.suma
#print axioms CodexBPrimeraDensa.subfamilia
