import LeyPositiva

/- Descenso sobre la órbita de la parte coprima con 3. -/
namespace NucleoPositivo
open Salidas Copa

def nucleo (n : Nat) : Nat :=
  if 0<n ∧ n%3=0 then nucleo (n/3) else n
termination_by n
decreasing_by omega

theorem puro {u : Nat} (hu : u%3≠0) : nucleo u=u := by
  rw [nucleo, if_neg (by omega)]

theorem triple (n : Nat) (hn : 0<n) : nucleo (3*n)=nucleo n := by
  rw [nucleo, if_pos (by omega), show 3*n/3=n by omega]

theorem quitar (i : Nat) {u : Nat} (hu : u%3≠0) : nucleo (3^i*u)=u := by
  induction i with
  | zero => simpa using puro hu
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,triple _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)),ih]

def Une (m n : Nat) := Junta (nucleo m) (nucleo n)

theorem Une.inv {m n : Nat} (h : Une m n) : Une n m := SaltoTrece.vuelta h

theorem Une.encadena {m n k : Nat} (h : Une m n) (g : Une n k) : Une m k :=
  TresUnos.trans h g

theorem por_dos (n : Nat) (hn : 0<n) : Une n (2*n) := by
  obtain ⟨i,u,rfl,hu⟩ := DosRaices.factor _ hn
  unfold Une
  rw [Nat.mul_left_comm 2, quitar _ hu, quitar _ (by omega : (2*u)%3≠0)]
  exact ⟨0,1,(dobles 1 u).symm⟩

theorem por_tres (n : Nat) (hn : 0<n) : Une n (3*n) := by
  unfold Une
  rw [triple n hn]
  exact ⟨0,0,rfl⟩

theorem impar (n : Nat) (ho : n%2=1) (hu : n%3≠0) : Une n ((3*n+1)/2) := by
  unfold Une
  rw [puro hu, puro (by omega : ((3*n+1)/2)%3≠0)]
  exact ⟨1,0,by simp only [iterar,T,if_neg (by omega : ¬n%2=0)]⟩

theorem impar_entero (n : Nat) (ho : n%2=1) (hu : n%3≠0) : Une n (3*n+1) := by
  have hh := por_dos ((3*n+1)/2) (by omega)
  rw [show 2*((3*n+1)/2)=3*n+1 by omega] at hh
  exact (impar n ho hu).encadena hh

theorem alto {a : Nat} (ha : 0<a) (h : DosRaices.Ley a) (n : Nat) (hn : 0<n) :
    Une n (3^a*n+1) := by
  have hr : (3^a*n+1)%3≠0 := by
    cases a with
    | zero => omega
    | succ a => rw [Nat.pow_succ',Nat.mul_assoc]; omega
  unfold Une
  rw [puro hr]
  obtain ⟨i,u,rfl,hu⟩ := DosRaices.factor _ hn
  rw [quitar _ hu,← Nat.mul_assoc,← Nat.pow_add]
  exact DosRaices.extender h (Nat.le_add_right _ _) u hu

def Cae (n : Nat) := ∃ m, 0<m ∧ m<n ∧ Une n m
def Desciende (H : Prop) := ∀ n, 1<n → H → Cae n

theorem concluir {H : Prop} (hd : Desciende H) (h : H) :
    CotaRama.Ley := by
  have todos (n : Nat) : 0<n → Llega (nucleo n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases he : n=1
      · rw [he, puro (by decide : 1%3≠0)]
        exact ⟨0,rfl⟩
      obtain ⟨m,hm,hu,hv⟩ := hd n (by omega) h
      exact (mismo_fin hv).mpr (ih m hu hm)
  intro n hn
  obtain ⟨k,v,rfl,ho⟩ := SaltoTrece.descomponer n hn
  apply (avanza _ k).mp
  rw [dobles]
  apply (avanza _ 1).mp
  have hr := todos ((3*v+1)/2) (by omega)
  rw [puro (by omega : ((3*v+1)/2)%3≠0)] at hr
  simpa only [iterar,T,if_neg (by omega : ¬v%2=0)] using hr

theorem equivalencia {a : Nat} (hd : Desciende (DosRaices.Ley a)) :
    CotaRama.Ley ↔ DosRaices.Ley a := by
  refine ⟨?_,concluir hd⟩
  intro h t ht
  exact CotaRama.comun (h _ (by omega)) (h _ (by unfold DosRaices.V; omega))

#print axioms alto
#print axioms equivalencia
end NucleoPositivo
