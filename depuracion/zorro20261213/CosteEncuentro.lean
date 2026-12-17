/- Cada flecha recibe un precio natural según su fuente.
   Las colas de los recorridos no se prolongan más allá del encuentro. -/
import EncuentroMarcas
namespace CosteEncuentro
open ComponenteTerminal SumideroTerminal EncuentroMarcas

inductive Ida (L H : Nat) (e c : Nat → Nat) : Nat → Nat → Nat → Prop where
  | fin {s : Nat} : Ida L H e c s s 0
  | paso {s t u k : Nat} : Flecha L H e s t → Ida L H e c t u k → Ida L H e c s u (c s+k)

inductive Camino (L H : Nat) (e c : Nat → Nat) : Nat → Nat → Nat → Prop where
  | fin {s : Nat} : Camino L H e c s s 0
  | ida {s t u k : Nat} : Flecha L H e s t → Camino L H e c t u k → Camino L H e c s u (c s+k)
  | vuelta {s t u k : Nat} : Flecha L H e t s → Camino L H e c t u k → Camino L H e c s u (c t+k)

variable {L H s t u v i j k : Nat} {e c : Nat → Nat}

theorem alargar (r : Ida L H e c s t i) (p : Flecha L H e t u) :
    Ida L H e c s u (i+c t) := by
  induction r with
  | fin => simpa using (Ida.paso (c:=c) p .fin)
  | paso f _ ih => rw [Nat.add_assoc]; exact .paso f (ih p)

theorem reducir (r : Camino L H e c s t k) :
    ∃ u i j, Ida L H e c s u i ∧ Ida L H e c t u j ∧ i+j≤k := by
  induction r with
  | fin => exact ⟨_,_,_,.fin,.fin,by omega⟩
  | ida f _ ih =>
    obtain ⟨u,i,j,a,b,h⟩ := ih
    exact ⟨u,_,j,.paso f a,b,by omega⟩
  | vuelta f _ ih =>
    obtain ⟨u,i,j,a,b,h⟩ := ih
    cases a with
    | fin => exact ⟨_,0,_,.fin,alargar b f,by omega⟩
    | paso g p =>
      rw [ComponenteTerminal.unica f g]
      exact ⟨_,_,_,p,b,by omega⟩

theorem apilar (r : Ida L H e c s u i) (p : Camino L H e c u t k) :
    Camino L H e c s t (i+k) := by
  induction r with
  | fin => simpa using p
  | paso f _ ih => rw [Nat.add_assoc]; exact .ida f (ih p)

theorem invertir (r : Ida L H e c t u j) :
    Camino L H e c u t j := by
  suffices h : ∀ s t u j k, Ida L H e c t u j → Camino L H e c t s k →
      Camino L H e c u s (j+k) by simpa using h _ _ _ _ _ r .fin
  intro s t u j k p
  induction p generalizing k with
  | fin => simp
  | paso f _ ih =>
    intro a
    rw [Nat.add_comm (c _) _,Nat.add_assoc]
    exact ih _ (.vuelta f a)

theorem exacto :
    (∃ n, Camino L H e c s t n ∧ n≤k) ↔
      ∃ u i j, Ida L H e c s u i ∧ Ida L H e c t u j ∧ i+j≤k := by
  constructor
  · rintro ⟨n,p,h⟩
    obtain ⟨u,i,j,a,b,z⟩ := reducir p
    exact ⟨u,i,j,a,b,by omega⟩
  rintro ⟨u,i,j,a,b,z⟩
  exact ⟨_,apilar a (invertir b),z⟩

theorem sinSalida (h : SinFlecha L H e s) :
    (∃ n, Camino L H e c s t n ∧ n≤k) ↔ ∃ j, Ida L H e c t s j ∧ j≤k := by
  rw [exacto]
  constructor
  · rintro ⟨u,i,j,p,q,r⟩
    cases p with
    | fin => exact ⟨j,q,by omega⟩
    | paso f _ => exact False.elim (h _ f)
  rintro ⟨j,p,q⟩
  exact ⟨_,_,_,.fin,p,by omega⟩
theorem costeFinito : Hacia L H e u s ↔ ∃ k, Ida L H e c s u k := by
  constructor
  · intro p
    induction p with
    | fin => exact ⟨_,.fin⟩
    | paso f _ ih =>
      obtain ⟨k,r⟩ := ih
      exact ⟨_,.paso f r⟩
  rintro ⟨k,p⟩
  induction p with
  | fin => exact .fin
  | paso f _ ih => exact .paso f ih

theorem red (f : Selector e) (a : Admite L s) (b : Admite L t) :
    RedHuellas.Red L H s t ↔ ∃ k, Camino L H e c (e s) (e t) k := by
  rw [EncuentroMarcas.exacto f a b]
  constructor
  · rintro ⟨u,p,q⟩
    obtain ⟨_,r⟩ := (costeFinito (c:=c)).mp p
    obtain ⟨_,z⟩ := (costeFinito (c:=c)).mp q
    exact ⟨_,apilar r (invertir z)⟩
  rintro ⟨k,r⟩
  obtain ⟨u,i,j,p,q,_⟩ := reducir r
  exact ⟨_,costeFinito.mpr ⟨i,p⟩,costeFinito.mpr ⟨j,q⟩⟩

theorem bloqueado (h : SinFlecha L H e s) (g : s≠1) :
    ¬Camino L H e c s 1 k := by
  intro p
  obtain ⟨_,r,_⟩ := (sinSalida h).mp ⟨_,p,Nat.le_refl _⟩
  generalize z : 1=a at r
  cases r with
  | fin => exact g z.symm
  | paso f _ =>
    rw [← z] at f
    exact SumideroTerminal.uno e _ f

end CosteEncuentro
#print axioms CosteEncuentro.bloqueado
#print axioms CosteEncuentro.red
#print axioms CosteEncuentro.exacto
#print axioms CosteEncuentro.sinSalida
