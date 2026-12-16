/- Una obstrucción válida incluso con las bajadas del visitante.
   Sólo se descartan dos tipos de salida V imposible. -/
import NueveOrigenes
namespace OchoHuella
open Salidas RaicesGrafo HuellaPrefijo VecinasPrefijo InversaHuellas

theorem filtro {b F : Nat} (f : FinImpar b F) (p : F%4=3) :
    b%4≠0 ∧ b%8≠5 := by
  obtain ⟨r,v,e,o,rfl⟩ := f
  match r with
  | 0 => omega
  | 1 => omega
  | n+2 =>
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at e
    omega

def libre : Nat → Nat → Bool
  | 0,a => decide (a<88)
  | n+1,a =>
    if a≤88 then decide (a<88) else
      ((a%2 != 0 && (a/2%4 == 0 || a/2%8 == 5)) || libre n (a/2)) &&
      (a%4 != 1 || libre n ((3*a+1)/4)) &&
      (a%3 != 2 || libre n ((2*a-1)/3))

theorem baja {a b n : Nat} (h : libre (n+1) a=true) (e : Baja a b) : libre n b=true := by
  by_cases u : a≤88
  · have c : b<88 := by unfold Baja at e; omega
    cases n <;> simp [libre,c, Nat.le_of_lt c]
  rw [libre,if_neg u] at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
  rcases e with ⟨p,rfl⟩|⟨_,q,w⟩|⟨q,w⟩|⟨_,_,rfl,t⟩
  · exact h.1.1.resolve_left (by omega)
  · rw [show b=(3*a+1)/4 by omega]
    exact h.1.2.resolve_left (by omega)
  · rw [show b=(2*a-1)/3 by omega]
    exact h.2.resolve_left (by omega)
  rw [show a=2*(a/2)+1 by omega] at t
  obtain ⟨F,r,s⟩ := mitad.mp t
  have := filtro r s
  exact h.1.1.resolve_left (by omega)

theorem sin {a n : Nat} (h : libre n a=true) : ¬Desde a 88 := by
  rintro ⟨k,b,w,t⟩
  have r : b=88 := by have := ultimo.mp t; unfold Inicio at this; omega
  clear t
  induction w generalizing n with
  | fin =>
    subst_vars
    cases n <;> simp [libre] at h
  | @paso a b k c p w ih =>
    cases n with
    | zero =>
      have v : a<88 := by simpa [libre] using h
      have z : b<88 := by unfold Baja at p; omega
      exact ih (by simpa [libre] using z : libre 0 b=true) r
    | succ n => exact ih (baja h p) r

def limpia : Nat → Nat → Bool
  | 0,a => decide (a=1 ∨ a=2)
  | n+1,a => if a=1 then true else libre 17 a && limpia n (T a)

theorem pequeno {a : Nat} (h : a=1 ∨ a=2) (j : Nat) : ¬Desde (iterar j a) 88 := by
  induction j generalizing a with
  | zero => exact sin (by simp [iterar,libre]; omega : libre 0 (iterar 0 a)=true)
  | succ j ih => exact ih (a:=T a) (by unfold T; split <;> omega)

theorem siempre {a n : Nat} (h : limpia n a=true) (j : Nat) : ¬Desde (iterar j a) 88 := by
  induction n generalizing a j with
  | zero => exact pequeno (by simpa [limpia] using h) _
  | succ n ih =>
    by_cases g : a=1
    · exact pequeno (Or.inl g) _
    rw [limpia,if_neg g,Bool.and_eq_true] at h
    cases j with
    | zero => exact sin h.1
    | succ j => exact ih h.2 j


def par (l : Nat) := limpia 108 (9*l+2) && limpia 108 (81*l+20)

theorem tramo (q : Nat) (h : (List.range 6).all (fun i => par (q+i))=true)
    {l : Nat} (c : q≤l ∧ l<q+6) : par l=true := by
  have z := List.all_eq_true.mp h (l-q) (List.mem_range.mpr (by omega))
  rwa [show q+(l-q)=l by omega] at z

set_option maxRecDepth 20000
set_option maxHeartbeats 80000000
private theorem v0 : (List.range 6).all (fun i => par (0+i))=true := by decide +kernel
private theorem v6 : (List.range 6).all (fun i => par (6+i))=true := by decide +kernel
private theorem v12 : (List.range 6).all (fun i => par (12+i))=true := by decide +kernel
private theorem v18 : (List.range 6).all (fun i => par (18+i))=true := by decide +kernel
private theorem v24 : (List.range 6).all (fun i => par (24+i))=true := by decide +kernel
private theorem v30 : (List.range 6).all (fun i => par (30+i))=true := by decide +kernel
private theorem v36 : (List.range 6).all (fun i => par (36+i))=true := by decide +kernel
private theorem v42 : (List.range 6).all (fun i => par (42+i))=true := by decide +kernel
private theorem v48 : (List.range 6).all (fun i => par (48+i))=true := by decide +kernel
private theorem v54 : (List.range 6).all (fun i => par (54+i))=true := by decide +kernel
private theorem v60 : (List.range 6).all (fun i => par (60+i))=true := by decide +kernel
private theorem v66 : (List.range 6).all (fun i => par (66+i))=true := by decide +kernel
private theorem v72 : (List.range 6).all (fun i => par (72+i))=true := by decide +kernel

theorem minimo {l a J : Nat} (p : Lado l a) (h : Huella J a 88) : 78≤l := by
  apply Nat.le_of_not_lt
  intro t
  have v : par l=true := by
    by_cases b0 : l<6
    · exact tramo 0 v0 (by omega)
    by_cases b6 : l<12
    · exact tramo 6 v6 (by omega)
    by_cases b12 : l<18
    · exact tramo 12 v12 (by omega)
    by_cases b18 : l<24
    · exact tramo 18 v18 (by omega)
    by_cases b24 : l<30
    · exact tramo 24 v24 (by omega)
    by_cases b30 : l<36
    · exact tramo 30 v30 (by omega)
    by_cases b36 : l<42
    · exact tramo 36 v36 (by omega)
    by_cases b42 : l<48
    · exact tramo 42 v42 (by omega)
    by_cases b48 : l<54
    · exact tramo 48 v48 (by omega)
    by_cases b54 : l<60
    · exact tramo 54 v54 (by omega)
    by_cases b60 : l<66
    · exact tramo 60 v60 (by omega)
    by_cases b66 : l<72
    · exact tramo 66 v66 (by omega)
    by_cases b72 : l<78
    · exact tramo 72 v72 (by omega)
    omega
  unfold par at v
  rw [Bool.and_eq_true] at v
  obtain ⟨j,_,u⟩ := h
  rcases p with rfl|rfl
  · exact siempre v.1 j u
  exact siempre v.2 j u

#print axioms filtro
#print axioms sin
#print axioms minimo
end OchoHuella
