/- Las salidas finales I y U no hacen falta al comparar dos huellas.
   Se conservan todas las ramas terminales, aunque el terminal no sea único. -/
import InversaHuellas
namespace TerminalesHuella
open Salidas VecinasPrefijo HuellaPrefijo InversaHuellas

def Ruta (a b : Nat) := ∃ n, Camino a n b
def Terminal (a : Nat) := ∀ b, ¬Baja a b
def Hoja (a b : Nat) := Ruta a b ∧ Terminal b
def Hojas (H x b : Nat) := ∃ i, i≤H ∧ Hoja (iterar i x) b

theorem mismo (a : Nat) : Ruta a a := ⟨0,.fin _⟩
theorem uno {a b : Nat} (p : Baja a b) : Ruta a b := ⟨1,.paso p (.fin _)⟩

theorem unir {a b c : Nat} (q : Ruta a b) (r : Ruta b c) : Ruta a c := by
  obtain ⟨n,p⟩ := q
  induction p with
  | fin => exact r
  | paso h _ ih =>
    obtain ⟨l,t⟩ := ih r
    exact ⟨l+1,.paso h t⟩

theorem unico {a G F : Nat} (h : FinImpar a F) (p : FinImpar a G) : F=G := by
  obtain ⟨r,u,b,o,rfl⟩ := h
  obtain ⟨s,v,e,f,rfl⟩ := p
  have y := b.symm.trans e
  have rs : r=s := by
    rcases Nat.lt_trichotomy r s with t|t|t
    · obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le t
      rw [g,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at y
      have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) y
      omega
    · exact t
    obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le t
    rw [g,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc] at y
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) y
    omega
  subst s
  rw [Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) y]

theorem clase {a : Nat} (g : 0<a) : Terminal a ↔
    a=1 ∨ ((a%12=3 ∨ a%12=7) ∧ ∃ F, FinImpar a F ∧ F%4=3) := by
  constructor
  · intro t
    by_cases b : a=1
    · exact Or.inl b
    obtain ⟨F,p,r⟩ := existe a
    have x := t (a/2)
    have y := t ((3*a+1)/4)
    have z := t ((2*a-1)/3)
    have par : a%2≠0 := fun h => x (Or.inl ⟨h,rfl⟩)
    have d : a%4≠1 := fun h => y (Or.inr (Or.inl ⟨by omega,h,by omega⟩))
    have u : a%3≠2 := fun h => z (Or.inr (Or.inr (Or.inl ⟨h,by omega⟩)))
    have v : F%4≠1 := fun f => x (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,F,p,f⟩)))
    exact Or.inr ⟨by omega,F,p,by omega⟩
  rintro (rfl|⟨c,F,p,r⟩) b h
  · unfold Baja at h; omega
  rcases h with h|h|h|⟨_,_,_,G,u,v⟩
  · omega
  · omega
  · omega
  have := unico p u
  omega

theorem hay {a : Nat} (g : 0<a) : ∃ b, Hoja a b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : Terminal a
    · exact ⟨_,mismo a,h⟩
    obtain ⟨b,f⟩ := Classical.byContradiction (fun p : ¬∃ b, Baja a b =>
      h fun b t => p ⟨b,t⟩)
    obtain ⟨m,n,_⟩ := menor g f
    obtain ⟨c,r,t⟩ := ih b n m
    exact ⟨c,unir (uno f) r,t⟩

theorem tres {n u : Nat} (p : (2^n*u)%3=0) : u%3=0 := by
  induction n with
  | zero => simpa using p
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at p
    apply ih
    omega

theorem mixto {a c F : Nat} (g : 3*a+1=2*(2*c+1)) (q : FinImpar c F) (f : F%4=3) :
    Baja a (a/2) ∧ Baja c (a/2) := by
  obtain ⟨r,u,e,o,rfl⟩ := q
  have v := tres (n:=r) (u:=u) (by omega)
  have h : FinImpar a (3*(3^r*u)) := by
    refine ⟨r+2,u/3,?_,by omega,?_⟩
    · rw [Nat.pow_add,Nat.mul_assoc]
      have z : u=3*(u/3) := by omega
      rw [z,Nat.mul_left_comm] at e
      rw [Nat.mul_left_comm]
      omega
    rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm 3]
    exact congrArg (fun i => 3^r*i) (by omega)
  exact ⟨Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,_,h,by omega⟩)),
    Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))⟩

theorem volver {b a : Nat} (g : 0<a) (p : Inicio b a) : Ruta b a := by
  rcases p with rfl|⟨h,e⟩|⟨rfl,q⟩
  · exact mismo _
  · exact uno (Or.inr (Or.inr (Or.inl ⟨h,e⟩)))
  exact uno ((inversa g).mpr (Or.inr (Or.inr (Or.inr ⟨rfl,q⟩))))

theorem encuentro {a b c : Nat} (g : 0<a) (h : 0<c) (p : Inicio b a) (q : Inicio b c) :
    ∃ d, Ruta a d ∧ Ruta c d := by
  have x := volver g p
  have y := volver h q
  rcases p with rfl|⟨_,e⟩|⟨rfl,F,t,f⟩
  · exact ⟨_,y,mismo _⟩
  · rcases q with rfl|⟨_,v⟩|⟨rfl,G,u,r⟩
    · exact ⟨_,mismo _,x⟩
    · exact ⟨_,mismo _,by rw [show c=a by omega]; exact mismo _⟩
    exact ⟨_,uno (mixto e u r).1,uno (mixto e u r).2⟩
  rcases q with z|⟨_,e⟩|⟨z,_⟩
  · subst c; exact ⟨_,mismo _,x⟩
  · exact ⟨_,uno (mixto e t f).2,uno (mixto e t f).1⟩
  exact ⟨_,mismo _,by rw [show c=a by omega]; exact mismo _⟩

theorem positivo {a : Nat} (g : 0<a) (i : Nat) : 0<iterar i a := by
  induction i generalizing a with
  | zero => exact g
  | succ i ih => exact ih (a:=T a) (by unfold T; split <;> omega)

theorem contiene {H x c : Nat} (p : Hojas H x c) : Huella H x c := by
  obtain ⟨i,t,⟨n,q⟩,_⟩ := p
  exact ⟨i,t,n,c,q,Or.inl rfl⟩

theorem equivalencia {H J x y : Nat} (g : 0<x) (h : 0<y) :
    (∃ b, Huella H x b ∧ Huella J y b) ↔ ∃ c, Hojas H x c ∧ Hojas J y c := by
  constructor
  · rintro ⟨b,⟨i,l,n,a,p,u⟩,j,m,k,d,q,v⟩
    obtain ⟨s,r,t⟩ := encuentro (cota (positivo g _) p).1 (cota (positivo h _) q).1
      (ultimo.mp u) (ultimo.mp v)
    have a' := (cota (positivo g _) p).1
    obtain ⟨c,w,z⟩ := hay (cota a' (Classical.choose_spec r)).1
    exact ⟨c,⟨i,l,unir ⟨n,p⟩ (unir r w),z⟩,j,m,unir ⟨k,q⟩ (unir t w),z⟩
  rintro ⟨c,p,q⟩
  exact ⟨c,contiene p,contiene q⟩

#print axioms clase
#print axioms mixto
#print axioms encuentro
#print axioms equivalencia
end TerminalesHuella
