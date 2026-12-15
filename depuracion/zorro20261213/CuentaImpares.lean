/- Gatas y Ratón. Si falta la transferencia al representante, aparece
   una aproximación por debajo a log 2/log 3. Sólo se pagan los impares. -/
import UmbralUno
namespace Franjas.Cuenta
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral
set_option maxHeartbeats 6000000

theorem impares {r i : Nat} (p : ∀ k≤i, r≤iterar k r) :
    (3*r-peso i r)*(2^i*iterar i r) ≤ 3*r*(3^peso i r*r) := by
  induction i with
  | zero => simp [iterar,peso]
  | succ i ih =>
    have g := ih fun k hk => p k (by omega)
    have s := p i (by omega)
    rw [(ultimo i r).1,(ultimo i r).2,Nat.pow_succ,Nat.pow_add,Nat.mul_assoc]
    rcases marcha (iterar i r) with ⟨a,e⟩|⟨a,e⟩
    · rw [a,Nat.pow_zero,Nat.mul_one,←e]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) g
    rw [a,Nat.pow_one,←e,Nat.mul_left_comm _ (2^i)]
    have m : (3*r-(peso i r+1))*(3*iterar i r+1)≤3*((3*r-peso i r)*iterar i r) := by
      by_cases d : 3*r≤peso i r
      · rw [Nat.sub_eq_zero_of_le (by omega : 3*r≤peso i r+1),Nat.zero_mul]; omega
      have f : 3*r-peso i r=(3*r-(peso i r+1))+1 := by omega
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 3,f,Nat.add_mul,Nat.one_mul]
      omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ m)
    rw [Nat.mul_left_comm _ 3,Nat.mul_left_comm (2^i)]
    exact Nat.le_trans (Nat.mul_le_mul_left 3 g) (Nat.le_of_eq (by ac_rfl))

def Brecha (r q a : Nat) :=
  0<q ∧ 3^a<2^q ∧ ∀ G : Nat, (G+1)*3^a≤G*2^q → 9*r≤2*(q+1)*(G+1)

theorem pesoBajo {a q : Nat} (b : 3^a<2^q) : 3*a<2*q := by
  have t : 3^(a*3)<2^(q*3) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_lt_pow_left b (by decide)
  have s : 2^(q*3)≤3^(2*q) := by
    rw [Nat.mul_comm q,Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) q
  have g : a*3<2*q := Nat.lt_of_not_ge fun e => Nat.not_le_of_gt
    (Nat.lt_of_lt_of_le t s) (Nat.pow_le_pow_right (by decide) e)
  omega

theorem necesaria {n h i : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Primera n i) (f : ¬Afin n i 1) :
    Brecha (n%2^i) (i-1) (peso i n-1) := by
  obtain ⟨m,b,y⟩ := linea hn l a e
  have no : ¬m<n%2^i := fun c => f ((exacto hn l a e y).mpr c)
  obtain ⟨_,_,sb,eb,em,_⟩ := y
  have hi := (Umbral.datos hn l a e).1
  have r := (residuo hn l).2.1
  have p : 14≤peso i n := by
    have v := (levantar (n:=n) (i:=21)).2
    rw [show 2^21=2097152 by decide,r,show peso 21 1989627=14 by decide] at v
    have := pesoCrece (n:=n) (by omega : 21≤i)
    omega
  have fac : 3^peso i n=3*3^(peso i n-1) := by
    rw [←Nat.pow_succ',show (peso i n-1).succ=peso i n by omega]
  have dos : 2^i=2*2^(i-1) := by rw [←Nat.pow_succ',show (i-1).succ=i by omega]
  have lt : 3^(peso i n-1)<2^(i-1) := by omega
  refine ⟨by omega,lt,?_⟩
  intro G salto
  have t : (G+1)*b≤G*2^i := by
    rw [eb,dos,Nat.mul_left_comm _ 2,Nat.mul_left_comm G 2]
    exact Nat.mul_le_mul_left _ salto
  have z := impares (fun j (u : j≤i) => suelo hn u (l.1 j (by omega)).1)
  rw [←(levantar (n:=n) (i:=i)).2,fac] at z
  have w : 3*b=2*(3*3^(peso i n-1)) := by rw [eb]; ac_rfl
  have s : 3*(n%2^i)≤(G+1)*peso i n := by
    apply Nat.le_of_not_lt
    intro v
    exact no (margen t (barato w (by decide) z (by omega : 3*m≤2*iterar i (n%2^i)))
      (Nat.two_pow_pos _) v).1
  have u := pesoBajo lt
  have g := Nat.mul_le_mul_right (G+1) (by omega : 3*peso i n≤2*(i-1+1))
  rw [Nat.mul_assoc,Nat.mul_comm (peso i n)] at g
  omega

#print axioms impares
#print axioms necesaria
end Franjas.Cuenta
