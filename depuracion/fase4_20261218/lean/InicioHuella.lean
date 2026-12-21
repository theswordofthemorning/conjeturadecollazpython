import HuellaPar

/- Se reduce la marca a un impar y se registra la primera llegada
   de F a 1. También se identifica la primera fecha del origen. -/
namespace HuellaPar
open Salidas ImparesSocio PuenteFases
variable {e s m X t y j b : ℕ}

def primera (j e m : ℕ) :=
  m%2=1 ∧ marca j e m ∧ ∀ k<j+e, referencia k m≠1

theorem quitar (p : marca s e m) (q : iterar t y+m=2^e*(X+1)) :
    ∃ i a c, i+a=t+e ∧ c%2=1 ∧ marca s a c ∧ iterar i y+c=2^a*(X+1) := by
  induction e generalizing t m with
  | zero =>
    have l := p.1
    have r := p.2.1
    rw [pow_zero] at r
    exact ⟨t,0,m,rfl,by omega,p,q⟩
  | succ e ih =>
    have f := p.1
    have g := p.2.1
    rcases Nat.mod_two_eq_zero_or_one m with a|a
    · rw [pow_succ',mul_assoc] at q
      rw [pow_succ'] at g
      have d : marca s e (m/2) := by
        refine ⟨by omega,by omega,?_⟩
        obtain ⟨r,b⟩ := p.2.2
        rw [← Nat.add_assoc s e 1] at r b
        rw [peso,a,add_zero] at b
        rw [referencia] at r
        rw [show F m=m/2 by rw [F,ite_eq_left a]] at b r
        exact ⟨r,by omega⟩
      have r : iterar (t+1) y + m/2=2^e*(X+1) := by
        rw [sumar,iterar,iterar]
        unfold T
        split <;> omega
      obtain ⟨i,k,u,w,h,l,g'⟩ := ih d r
      exact ⟨i,k,u,by omega,h,l,g'⟩
    · exact ⟨t,e+1,m,rfl,a,p,q⟩

theorem primera_fecha (h : m%2=1) (p : marca s e m) :
    ∃ j≤s, primera j e m := by
  let H : ∃ k, referencia k m=1 := ⟨s+e,p.2.2.1⟩
  let i := Nat.find H
  have hi : referencia i m=1 := Nat.find_spec H
  have l : i≤s+e := Nat.find_min' H p.2.2.1
  obtain ⟨k,d⟩ := Nat.exists_eq_add_of_le l
  have w := p.2.2.2
  rw [d,(concatenar k i m).2,hi,(fijo k).2] at w
  have u : peso i m + e=i := by omega
  refine ⟨peso i m,by omega,h,⟨p.1,p.2.1,?_⟩,?_⟩
  · rw [u]
    exact ⟨hi,u⟩
  · rw [u]
    intro n a
    exact Nat.find_min H a

def cita (b X j : ℕ) := ∃ y D, 0<y ∧ y<b ∧ iterar D y=iterar j X
def acceso (b X j : ℕ) :=
  ∃ e m y t, primera j e m ∧ 0<y ∧ y<b ∧ iterar t y+m=2^e*(X+1)

theorem ida (d : b≤X) (l : 2^s ∣ X+1) (h : cita b X s) :
    ∃ j ≤ s, acceso b X j := by
  obtain ⟨z,D,p,u,q⟩ := h
  obtain ⟨t,e,m,_,a,r⟩ := necesita l (lt_of_lt_of_le u d) q
  obtain ⟨i,v,c,_,k,w,f⟩ := quitar a r
  obtain ⟨j,h',g⟩ := primera_fecha k w
  exact ⟨j,h',v,c,z,i,g,p,u,f⟩

theorem vuelta (l : 2^s ∣ X+1) (h : acceso b X s) : cita b X s := by
  obtain ⟨e,m,z,t,q,p,u,r⟩ := h
  exact ⟨z,t+(s+e),p,u,devuelve l q.2.1 r⟩

theorem primera_cita (d : b≤X) (l : 2^s ∣ X+1) :
    (cita b X s ∧ ∀ j<s, ¬cita b X j) ↔
    (acceso b X s ∧ ∀ j<s, ¬acceso b X j) := by
  constructor
  · rintro ⟨a,p⟩
    have f (j) (h : j<s) (g : acceso b X j) : False :=
      p j h (vuelta (dvd_trans (pow_dvd_pow 2 h.le) l) g)
    obtain ⟨i,h,g⟩ := ida d l a
    rcases h.eq_or_lt with e|e
    · exact ⟨e ▸ g,f⟩
    · exact (f i e g).elim
  · rintro ⟨a,p⟩
    refine ⟨vuelta l a,?_⟩
    intro j h g
    obtain ⟨i,w,k⟩ := ida d (dvd_trans (pow_dvd_pow 2 h.le) l) g
    exact p i (lt_of_le_of_lt w h) k

#print axioms quitar
#print axioms primera_fecha
#print axioms ida
#print axioms vuelta
#print axioms primera_cita
end HuellaPar
