/- Faltan exponentes pequeños del factor tres y tres progresiones de raíces. -/
import EscalaTres

namespace DosRaices
open Salidas Copa TresUnos SaltoTrece

def Falta (r t : Nat) :=
  1≤r ∧ r≤47 ∧ t%3≠0 ∧ ((3^r*t)%4=3 ∨ (r=2 ∧ t%8=5))

def Restantes := ∀ r t, Falta r t → Junta (3^r*t) t

theorem caso_tres {n : Nat} (hp : Preguntas) (hf : Restantes) (hn : 0<n)
    (ht : n%3=0) (ho : n%4=3) : ∃ m, 0<m ∧ m<n ∧ Junta n m := by
  obtain ⟨i,u,he,hu⟩ := factor n hn
  have hi : 1≤i := by
    cases i with
    | zero => simp at he; omega
    | succ => omega
  have hv := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 1≤3) hi)
  refine ⟨u,by omega,by omega,?_⟩
  rw [he] at ho ⊢
  by_cases he' : 48≤i
  · exact alto hp he' hu
  exact hf i u ⟨hi,by omega,hu,Or.inl ho⟩

theorem treinta_uno {n : Nat} (hn : n%36=31) :
    Junta n ((8*n-5)/9) := by
  refine ⟨0,3,?_⟩
  rw [iterar,iterar,paso ((4*n-1)/3) (by omega),iterar,paso (2*n) (by omega),
      iterar,paso n (by omega)]
  rfl

theorem caso_siete {n : Nat} (hf : Restantes) (hn : n%12=7) :
    ∃ m, 0<m ∧ m<n ∧ Junta n m := by
  by_cases he : n%36=31
  · exact ⟨(8*n-5)/9,by omega,by omega,treinta_uno he⟩
  let m := (2*n+1)/3
  have hg : Falta 2 m := by
    refine ⟨by decide,by decide,?_,Or.inr ⟨rfl,?_⟩⟩ <;> unfold m <;> omega
  exact ⟨m,by unfold m; omega,by unfold m; omega,trans (siete_doce hn) (hf _ _ hg)⟩

theorem menor_base (hp : Preguntas) (hf : Restantes) {n : Nat} (hn : 1<n) :
    ∃ m, 0<m ∧ m<n ∧ Junta n m := by
  by_cases he : n%2=0
  · refine ⟨n/2,by omega,by omega,1,0,?_⟩
    simp [iterar,T,he]
  by_cases hv : n%3=2
  · refine ⟨(2*n-1)/3,by omega,by omega,0,1,?_⟩
    rw [iterar,iterar,paso n (by omega)]
    rfl
  by_cases hb : n%4=1
  · refine ⟨(3*n+1)/4,by omega,by omega,2,0,?_⟩
    rw [iterar,iterar,paso ((3*n+1)/2) (by omega),iterar,paso ((3*n+1)/4) (by omega)]
    rfl
  by_cases ht : n%3=0
  · exact caso_tres hp hf (by omega) ht (by omega)
  exact caso_siete hf (by omega)

theorem pendientes : CotaRama.Ley ↔ Preguntas ∧ Restantes := by
  constructor
  · intro h
    refine ⟨equivalencia.mp (extender (unidad.mp h) (by decide)),?_⟩
    intro r t hr
    have ht : 0<t := by have := hr.2.2.1; omega
    exact CotaRama.comun (h _ (Nat.mul_pos (Nat.pow_pos (by decide)) ht)) (h _ ht)
  rintro ⟨hp,hf⟩ n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases he : n=1
    · exact ⟨0,he⟩
    obtain ⟨m,hm,hl,hg⟩ := menor_base hp hf (by omega : 1<n)
    exact (mismo_fin hg).mpr (ih m hl hm)

#print axioms caso_tres
#print axioms caso_siete
#print axioms pendientes
end DosRaices
