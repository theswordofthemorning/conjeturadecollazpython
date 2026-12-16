/- Una componente sin salida exterior contiene una repetición efectiva.
   Se conserva la alternativa de ciclo en la reducción. -/
import RedInterior
namespace SalidaInterior
open Salidas TerminalesHuella ComponenteTerminal RedHuellas
open MaximoFibra RetornoElegido PasoInterior InduccionImpares

variable {h H L x i j t l v : Nat}

def En (L H x i : Nat) := Admite L (iterar i x) ∧ Red L H x (iterar i x)
def Salida (L H x j : Nat) :=
  ¬Admite L (9*j+2) ∧ ∃ l t, Red L H x (9*l+2) ∧ Admite L (9*l+2) ∧ Primero l j t
def Ciclo (L H x : Nat) :=
  ∃ i t, En L H x i ∧ 0<t ∧ iterar t (iterar i x)=iterar i x

theorem ampliar {M K y : Nat} (p : Red L H x y) (a : L≤M) (b : H≤K) : Red M K x y := by
  induction p with
  | hoja h q u =>
    obtain ⟨n,i,v⟩ := u
    exact .hoja (Nat.lt_of_lt_of_le h a) q ⟨n,Nat.le_trans i b,v⟩
  | vuelta _ ih => exact .vuelta ih
  | unir _ _ ih ij => exact .unir ih ij

theorem siguiente (m : 13≤h) (k : 6*h/5≤H)
    (u : ¬∃ j, Salida (2^(h+1)) H x j) (a : En (2^(h+1)) H x i) :
    ∃ d, i<d ∧ En (2^(h+1)) H x d := by
  obtain ⟨j,w⟩ := clasificar a.1
  obtain ⟨l,t,e,v⟩ := w.2
  have r := a.2
  have b := a.1
  rw [e] at r b
  have z : Admite (2^(h+1)) (9*j+2) := Classical.byContradiction fun d =>
    u ⟨j,d,l,t,r,b,v⟩
  refine ⟨i+t,Nat.lt_add_of_pos_right v.1,?_⟩
  unfold En
  rw [sumar,e,v.2.1]
  exact ⟨z,.unir r (enlace b v m k z)⟩

theorem agotar (u : ¬Ciclo L H x) (n : Nat) :
    ∃ t, ∀ i, t≤i → En L H x i → n≤iterar i x := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨b,f⟩ := ih
    by_cases v : ∃ i, b≤i ∧ En L H x i ∧ iterar i x=n
    · obtain ⟨i,k,w,p⟩ := v
      refine ⟨i+1,fun j g q => ?_⟩
      have z := f j (by omega) q
      have y : iterar j x≠n := by
        intro a
        apply u
        refine ⟨i,j-i,w,by omega,?_⟩
        rw [← sumar,show i+(j-i)=j by omega,a,p]
      omega
    refine ⟨b,fun i g q => ?_⟩
    have z := f i g q
    have y : iterar i x≠n := fun a => v ⟨i,g,q,a⟩
    omega

theorem alternativa (m : 13≤h) (k : 6*h/5≤H) (w : Admite (2^(h+1)) x) :
    (∃ j, Salida (2^(h+1)) H x j) ∨ Ciclo (2^(h+1)) H x := by
  by_cases u : ∃ j, Salida (2^(h+1)) H x j
  · exact Or.inl u
  right
  apply Classical.byContradiction
  intro q
  have z : ∀ t, ∃ i, t≤i ∧ En (2^(h+1)) H x i := by
    intro t
    induction t with
    | zero =>
      obtain ⟨s,p⟩ := hay (admitePos w)
      obtain ⟨l,d,a⟩ := w
      have r : Red (2^(h+1)) H x s := .hoja d a ⟨0,Nat.zero_le _,p⟩
      exact ⟨0,Nat.zero_le _,⟨l,d,a⟩,.unir r (.vuelta r)⟩
    | succ t ih =>
      obtain ⟨i,b,p⟩ := ih
      obtain ⟨j,c,y⟩ := siguiente m k u p
      exact ⟨j,by omega,y⟩
  obtain ⟨t,f⟩ := agotar q (81*2^(h+1)+21)
  obtain ⟨i,r,p⟩ := z t
  have y := f i r p
  obtain ⟨l,d,a|a⟩ := p.1 <;> omega

theorem subir {g K : Nat} (s : Salida (2^(h+1)) H x j) (m : 13≤g)
    (a : 2^(h+1)≤2^(g+1)) (k : H≤K) (b : 6*g/5≤K)
    (q : Admite (2^(g+1)) (9*j+2)) : Red (2^(g+1)) K x (9*j+2) := by
  obtain ⟨_,l,t,r,⟨n,u,y⟩,v⟩ := s
  exact .unir (ampliar r a k) (enlace ⟨n,Nat.lt_of_lt_of_le u a,y⟩ v m b q)

end SalidaInterior
#print axioms SalidaInterior.agotar
#print axioms SalidaInterior.alternativa
#print axioms SalidaInterior.subir
