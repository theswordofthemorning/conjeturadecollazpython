/- Una coincidencia entre sitios del representante da un ciclo del
   representante. No se supone que los sitios levantados coincidan. -/
import CuentaImpares
import DemoraExacta
namespace Franjas.Cuenta
open Salidas Reinicios AlturaVecinas Capas Plazos Escala Umbral
set_option maxHeartbeats 6000000

theorem minimo (f : Nat → Nat) (q : Nat) : ∃ j≤q, ∀ k≤q, f j≤f k := by
  induction q with
  | zero =>
    exact ⟨0,Nat.le_refl _,fun k t => by simp [show k=0 by omega]⟩
  | succ q ih =>
    obtain ⟨j,h,u⟩ := ih
    by_cases v : f (q+1)≤f j
    · refine ⟨q+1, by omega, fun k t => ?_⟩
      rcases Nat.eq_or_lt_of_le t with g|g
      · rw [g]; exact Nat.le_refl _
      exact Nat.le_trans v (u k (by omega))
    refine ⟨j, by omega, fun k t => ?_⟩
    rcases Nat.eq_or_lt_of_le t with g|g
    · rw [g]; omega
    exact u k (by omega)

theorem periodo {x q : Nat} (_b : 0<q) (t : iterar q x=x) :
    ∃ j≤q, iterar q (iterar j x)=iterar j x ∧
      ∀ k≤q, iterar j x≤iterar k (iterar j x) := by
  obtain ⟨j,h,u⟩ := minimo (fun k => iterar k x) q
  have v (a : Nat) : iterar (q+a) x=iterar a x := by rw [←Cuarta.sumar,t]
  refine ⟨j,h,by rw [Cuarta.sumar,Nat.add_comm,v],?_⟩
  intro k hk
  rw [Cuarta.sumar]
  by_cases z : j+k≤q
  · exact u _ z
  have r := v (j+k-q)
  rw [show q+(j+k-q)=j+k by omega] at r
  rw [r]
  exact u (j+k-q) (by omega)

theorem vuelta {x r q : Nat} (hr : 0<r) (b : 0<q)
    (p : ∀ k≤q, r≤iterar k x) (t : iterar q x=x) :
    ∃ a, Brecha r q a := by
  obtain ⟨j,h,v,u⟩ := periodo b t
  let y := iterar j x
  have g : r≤y := p j h
  have w := pendiente y q
  change iterar q y = y at v
  rw [v] at w
  have z := Nat.le_of_mul_le_mul_right w (by omega : 0<y)
  have d : 3^peso q y < 2^q := by
    have odd : 3^peso q y%2=1 := by rw [Nat.pow_mod]; simp
    rw [show 2^q=2*2^(q-1) by rw [←Nat.pow_succ',show (q-1).succ=q by omega]] at z ⊢
    omega
  refine ⟨peso q y,b,d,?_⟩
  intro G s
  have c := impares (r:=y) u
  rw [v] at c
  have f : 3*y≤(G+1)*peso q y := by
    apply Nat.le_of_not_lt
    intro h
    exact Nat.lt_irrefl _ (margen s c (Nat.two_pow_pos _) h).1
  have lt := pesoBajo d
  have m := Nat.mul_le_mul_right (G+1) (by omega : 3*peso q y≤2*(q+1))
  rw [Nat.mul_assoc,Nat.mul_comm (peso q y)] at m
  omega

def Codifica (r N : Nat) :=
  ∃ f : Nat → Nat, (∀ j≤N, f j<N) ∧
    ∀ j k, j<k → k≤N → f j=f k → iterar (21+j) r=iterar (21+k) r

theorem acotar {n h i L N : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (e : Primera n i) (f : ¬Afin n i 1) (r0 : 0<n%2^i)
    (cod : N+L+21<i → Codifica (n%2^i) N) :
    ∃ q≤i, q≤N+L+21 ∧ ∃ p, Brecha (n%2^i) q p := by
  by_cases d : i≤N+L+21
  · exact ⟨i-1,by omega,by omega,_,necesaria hn l a e f⟩
  obtain ⟨c,lim,igual⟩ := cod (by omega)
  apply Classical.byContradiction
  intro no
  have v := palomar (m:=N+1) (n:=N) c (fun j t => lim j (by omega))
  apply Nat.not_succ_le_self N
  apply v
  intro j k jk km rep
  have u := igual j k jk (by omega) rep
  let x := iterar (21+j) (n%2^i)
  have t : iterar (k-j) x=x := by
    unfold x
    rw [Cuarta.sumar,show 21+j+(k-j)=21+k by omega,u]
  have p : ∀ z≤k-j, n%2^i≤iterar z x := by
    intro z hz
    unfold x
    rw [Cuarta.sumar]
    exact suelo hn (by omega) (l.1 _ (by omega)).1
  exact no ⟨k-j,by omega,by omega,vuelta r0 (by omega) p t⟩

#print axioms periodo
#print axioms vuelta
#print axioms acotar
end Franjas.Cuenta
