/- Comparar la llegada a 1 con la misma familia de representantes de 729. -/
import FrecuenciaRama
import TablaLlegada

namespace FrecuenciaRama
open Salidas Copa NucleoPositivo PlazoRama PodaM

def base (p k : Nat) := 3^p*(6*k+1)+1

theorem descenso729 (h : ∀ t, t%3≠0 → (Llega t ↔ Llega (729*t))) : CotaRama.Ley := by
  have hr : LlegadaNucleo.Regla (3^7) := by
    intro n ho hu
    have he : Junta (729*n) (2187*n+1) := by
      refine ⟨1,1,?_⟩
      simp only [iterar,T]
      rw [if_neg (by omega),if_pos (by omega)]
      omega
    unfold LlegadaNucleo.Coincide
    rw [puro hu,puro (show (3^7*n+1)%3≠0 by omega)]
    exact Iff.trans (h n hu) (mismo_fin he)
  have todos (n : Nat) : 0<n → Llega (nucleo n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases he : n=1
      · rw [he,puro (by decide : 1%3≠0)]
        exact ⟨0,rfl⟩
      obtain ⟨m,hm,hu,hv⟩ := LlegadaNucleo.Tabla.descenso n (by omega) hr
      exact Iff.mpr hv (ih m hu hm)
  intro n hn
  obtain ⟨k,v,rfl,ho⟩ := SaltoTrece.descomponer n hn
  apply (avanza _ k).mp
  rw [dobles]
  apply (avanza _ 1).mp
  have hv := todos ((3*v+1)/2) (by omega)
  rw [puro (by omega : ((3*v+1)/2)%3≠0)] at hv
  simpa only [iterar,T,if_neg (by omega : ¬v%2=0)] using hv

theorem por_fila {p : Nat} (hp : 1≤p) : CotaRama.Ley ↔
    ∀ k, Llega (base p k) ↔ Llega (729*base p k) := by
  constructor
  · intro h k
    exact iff_of_true (h _ (by unfold base; omega)) (h _ (by unfold base; omega))
  intro h
  apply descenso729
  intro t ht
  obtain ⟨i,n,_,hn,he⟩ := representante p t hp ht
  have hh := h (n/6)
  unfold base at hh
  rw [show 6*(n/6)+1=n by omega,←he,Nat.mul_left_comm 729] at hh
  rw [← avanza (2^i*t) i,← avanza (2^i*(729*t)) i,dobles,dobles] at hh
  exact hh

def Resta729 (p k : Nat) :=
  ¬Apto (escalaQ k+1) 0 6 (base p k) (729*base p k)

theorem frecuencia {p : Nat} (hp : 1≤p) : CotaRama.Ley ↔
    ∀ k, Resta729 p k → Ambos (base p k) (729*base p k) := by
  constructor
  · intro h k _
    exact dos (h _ (by unfold base; omega)) (h _ (by unfold base; omega))
  intro h
  apply (por_fila hp).mpr
  intro k
  by_cases hu : Resta729 p k
  · exact (h k hu).equiv (by unfold base; omega) (by unfold base; omega)
  unfold Resta729 at hu
  have hg := Classical.byContradiction hu
  exact mismo_fin (cert hg).junta

#print axioms descenso729
#print axioms por_fila
#print axioms frecuencia
end FrecuenciaRama
