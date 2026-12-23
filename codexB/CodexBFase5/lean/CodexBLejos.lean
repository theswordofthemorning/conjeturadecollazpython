import CodexBVisitante

/- Codex B · Separación sin cota en un solo padre de la lista de fase 4.
   La visita en fecha cero está certificada en toda la subfamilia. -/
namespace CodexBLejos
open Salidas CodexBIdentidad CodexBVisita CodexBFila CodexBPrimerExceso
open CodexBFinito CodexBPermanencia CodexBEnlaceFG CodexBPotencialCaja
variable {x y K s C i : ℕ}

def Padre (x : ℕ) : Prop := x%589824=524287
def bits (C : ℕ) := 2*C+16
def tritos (C : ℕ) := 4*C+1

theorem listo (a : 16≤s) (b : 2≤K) (h : 2^s ∣ x+1)
    (g : 3^K ∣ x-1) (p : 1<x) : Padre x ∧ Admite x ∧ Fila x := by
  have m := dvd_trans (pow_dvd_pow 2 a) h
  have u := dvd_trans (pow_dvd_pow 3 b) g
  change 65536∣x+1 at m
  change 9∣x-1 at u
  unfold Padre Admite Fila
  omega

theorem cero (p : Admite x) (h : Fila x) (g : 0<y) (l : y<x)
    (e : iterar i y=x) : Primera x 0 ∧ CodexBFila.mayor x=x ∧ ¬Empate x := by
  have a : Primera x 0 := ⟨⟨y,g,l,i,e⟩,fun _ r=>by omega⟩
  have j : clave (iterar 0 x)=x := by
    change clave x=x
    rw [clave,ite_eq_left (show x%3=1 from h)]
  have k := (baja h).mpr ⟨p,0,a,j⟩
  exact ⟨a,k.2.symm,k.1⟩

theorem espera (a : 0<C) (b : 2*C≤s) (h : 2^s ∣ x+1)
    (l : 3^(tritos C) ∣ x-1) (p : 1<x) :
    Activo (C*x) x ∧
    (∀ y<x, ∀ i, iterar i y=x → ∃ j≤i, C*x<iterar j y) := by
  have z := CodexBCaja.alto a b h l p
  refine ⟨z,?_⟩
  intro y q i e
  by_contra! w
  exact sin_entrada (x:=x) (s:=0) (u:=x+1) (B:=C*x)
    (by simp) p l (by
      have t := Nat.le_of_dvd (show 0<x-1 by omega) l
      have v : tritos C<3^(tritos C) := Nat.lt_pow_self (by decide)
      have r := congrArg (fun z=>4*C*z) (show x-1+1=x by omega)
      unfold tritos at *
      linarith only [t,v,r]) w q e

theorem progresion (C : ℕ) (a : 0<C) :
    ∃ A, 1<A ∧ ∀ j, let x := A+2^(bits C)*3^(2*tritos C)*j
      Padre x ∧ Primera x 0 ∧ (∃ y, 0<y ∧ y<x ∧ iterar (3*tritos C) y=x) ∧
      Activo (C*x) x ∧ (∀ y<x, ∀ i, iterar i y=x → ∃ k≤i, C*x<iterar k y) ∧
      (∃ n, Enlace n x ∧ C*x<2*n) := by
  obtain ⟨A,w,g⟩ := CodexBVisitante.progresion (bits C) (tritos C)
    (by unfold bits;omega) (by unfold tritos;omega)
  refine ⟨A,w,?_⟩
  intro j
  let x := A+2^(bits C)*3^(2*tritos C)*j
  obtain ⟨r,t,y,u,l,e⟩ := g j
  have hx : 1<x := by unfold x;omega
  obtain ⟨f,p,q⟩ := listo (by unfold bits;omega : 16≤bits C)
    (by unfold tritos;omega : 2≤tritos C) r t hx
  obtain ⟨s,m,_⟩ := cero p q u l e
  obtain ⟨b,d⟩ := espera a (by unfold bits;omega : 2*C≤bits C) r t hx
  refine ⟨f,s,⟨y,u,l,e⟩,b,d,?_⟩
  obtain ⟨n,h,v⟩ := CodexBEnlaceFG.desde q
  refine ⟨n,h,?_⟩
  have k := (lista_iff p (Nat.le_mul_of_pos_left _ a)).mp b
  exact lt_of_not_ge (fun z=>k ⟨n,h.1,z,h.2.2.trans m⟩)

theorem sin_cota (M : ℕ) :
    ∃ A D, 0<D ∧ ∀ j, Padre (A+D*j) ∧ Primera (A+D*j) 0 ∧
      ∃ n, Enlace n (A+D*j) ∧ M*(A+D*j)<n := by
  obtain ⟨A,_,u⟩ := progresion (2*(M+1)) (by omega)
  refine ⟨A,2^(bits (2*(M+1)))*3^(2*tritos (2*(M+1))),by positivity,?_⟩
  intro j
  obtain ⟨a,b,_,_,_,n,h,r⟩ := u j
  rw [mul_assoc] at r
  exact ⟨a,b,n,h,lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : M≤M+1))
    (Nat.lt_of_mul_lt_mul_left r)⟩

end CodexBLejos

#print axioms CodexBLejos.listo
#print axioms CodexBLejos.cero
#print axioms CodexBLejos.espera
#print axioms CodexBLejos.progresion
#print axioms CodexBLejos.sin_cota
