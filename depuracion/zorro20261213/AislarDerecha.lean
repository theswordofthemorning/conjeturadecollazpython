/- Una componente del grafo formada exactamente por el prefijo de y. -/
import FormasDerecha
import GrafoAnteriores

namespace RachaDerecha
open Salidas GrafoAnteriores

def Prefijo (k H a : Nat) := ∃ i, i≤H ∧ iterar i (81*k+20)=a
def Aislado (k H : Nat) := ∀ a j, Sitio k a → j≤H → ¬Prefijo k H (iterar j a)

theorem componente {k H a b : Nat} (p : Aislado k H) (e : Conecta k H a b) :
    Prefijo k H a ↔ Prefijo k H b := by
  have f : ∀ a, Sitio k a → ¬Prefijo k H a := fun a t => p a 0 t (Nat.zero_le H)
  induction e with
  | @tramo l i a u v w =>
    rcases w with rfl|rfl
    · have g : Sitio k (9*l+2) := Or.inl ⟨l,u,rfl⟩
      exact iff_of_false (f _ g) (p _ i g v)
    · by_cases h : l=k
      · subst l
        exact iff_of_true ⟨0,Nat.zero_le H,rfl⟩ ⟨i,v,rfl⟩
      · have g : Sitio k (81*l+20) := Or.inr ⟨l,by omega,rfl⟩
        exact iff_of_false (f _ g) (p _ i g v)
  | @previo l u =>
    exact iff_of_false (f _ (Or.inl ⟨l,by omega,rfl⟩)) (f _ (Or.inr ⟨l,u,rfl⟩))
  | invertir _ ih => exact ih.symm
  | sumar _ _ ih ij => exact ih.trans ij

theorem dividir {k H i : Nat} (p : 2^H ∣ 81*k+21) (h : i≤H) :
    ∃ v, 81*k+21=2^i*v := Nat.dvd_trans (Nat.pow_dvd_pow 2 h) p

theorem pendiente {k H : Nat} (p : Aislado k H) (s : 2^H ∣ 81*k+21) :
    ¬Conecta k H (9*k+2) (81*k+20) ∧ ¬BajoEnRed k H (81*k+20) := by
  have g : Prefijo k H (81*k+20) := ⟨0,Nat.zero_le H,rfl⟩
  constructor
  · intro e
    exact p _ 0 (Or.inl ⟨k,Nat.le_refl k,rfl⟩) (Nat.zero_le H) ((componente p e).mpr g)
  · rintro ⟨z,c,_,l⟩
    obtain ⟨i,h,e⟩ := (componente p c).mp g
    obtain ⟨v,u⟩ := dividir s h
    have j := Triangulo.racha i (81*k+20) v u
    have a := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) i)
    omega

theorem aislar {k r H : Nat} (b : 0<k) (h : 2≤r) (m : 3^r∣k) (s : 2^H ∣ 81*k+21)
    (z : 21*2^H<52*3^(r+4)) : Aislado k H := by
  rintro a j p g ⟨i,l,e⟩
  obtain ⟨t,f⟩ := m
  obtain ⟨v,u⟩ := dividir s l
  have := (cotaContacto h (i:=i) (j:=j) ⟨t,k,v,a,f,b,u,p,e.symm⟩).2
  have := Nat.pow_le_pow_right (by decide : 0<2) (show j-i≤H by omega)
  omega

theorem escala (H : Nat) (h : 10≤H) :
    ∃ r, 2≤r ∧ 21*2^H<52*3^(r+4) ∧ 64*3^r<2^H := by
  induction H with
  | zero => omega
  | succ H ih =>
    by_cases g : H<10
    · rw [show H=9 by omega]
      exact ⟨2,by decide,by decide,by decide⟩
    obtain ⟨r,b,u,z⟩ := ih (by omega)
    by_cases s : 21*2^(H+1)<52*3^(r+4)
    · rw [Nat.pow_succ] at s ⊢
      exact ⟨r,b,s,by omega⟩
    · refine ⟨r+1,by omega,?_,?_⟩
      · rw [show r+1+4=r+4+1 by omega,Nat.pow_succ 2,Nat.pow_succ 3]; omega
      · rw [Nat.pow_add 3 r 4] at s
        rw [Nat.pow_succ]; omega
theorem intervalo {a q l : Nat} (p : q%2=1) (b : q*2^l<a) :
    ∃ k n, a≤k ∧ k<2*a ∧ q ∣ k ∧ 81*k+21=2^l*n := by
  let u := a/q+1
  have e : a<q*u ∧ q*u≤a+q := by
    have g := Nat.mod_add_div a q
    have z := Nat.mod_lt a (by omega : 0<q)
    unfold u
    rw [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨v,n,t,s⟩ := CosteAcceso.levantar l (81*q) (81*(q*u)+21) (by omega)
  have r := Nat.mul_le_mul_left q (show v+1≤2^l by omega)
  rw [Nat.mul_add,Nat.mul_one] at r
  refine ⟨q*(v+u),n,?_,?_,⟨v+u,rfl⟩,?_⟩
  · rw [Nat.mul_add]; omega
  · rw [Nat.mul_add]; omega
  · rw [Nat.mul_add q v, Nat.mul_add 81]
    rw [Nat.mul_assoc 81 q v] at s
    omega

theorem franja {h H : Nat} (u : 10≤H) (c : 2*H≤h+6) :
    ∃ k, 2^h≤k ∧ k<2^(h+1) ∧ Aislado k H ∧
      ¬Conecta k H (9*k+2) (81*k+20) ∧ ¬BajoEnRed k H (81*k+20) := by
  obtain ⟨r,b,z,l⟩ := escala H u
  have g := Nat.pow_le_pow_right (by decide : 0<2) c
  rw [Nat.pow_add 2 h, Nat.two_mul,Nat.pow_add] at g
  have e := Nat.mul_lt_mul_of_pos_right l (Nat.pow_pos (n:=H) (by decide : 0<2))
  rw [Nat.mul_assoc] at e
  have a : 3^r*2^H<2^h := by omega
  obtain ⟨k,n,p,q,s,f⟩ := intervalo (by rw [Nat.pow_mod]; simp) a
  have d := Nat.pow_pos (n:=h) (by decide : 0<2)
  have j := aislar (k:=k) (by omega) b s ⟨n,f⟩ z
  exact ⟨k,p,by rw [Nat.pow_succ]; omega,j,pendiente j ⟨n,f⟩⟩

#print axioms componente
#print axioms pendiente
#print axioms aislar
#print axioms escala
#print axioms franja
end RachaDerecha
