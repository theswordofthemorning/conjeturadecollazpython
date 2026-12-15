/- Gatas y Ratón. Margen de una millonésima en todos los levantamientos. -/
import TechoFisico
namespace Franjas.Millones
open Salidas Reinicios AlturaVecinas Capas Plazos Escala
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

-- Holgura para los denominadores cortos.
def compara (h k : Nat) : Bool :=
  459*2^h < 512*3^k || 100*3^k ≤ 88*2^h

set_option maxHeartbeats 65000000 in
theorem tabla : (List.range 73).all fun h =>
    (List.range 73).all fun k => compara h k := by decide +kernel

theorem corta {i j k : Nat} (a : j≤i) (c : i≤72) (d : k≤i)
    (f : 512*(2^j*3^k)≤459*2^i) : 100*(2^j*3^k)≤88*2^i := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp tabla (i-j)
    (List.mem_range.mpr (by omega))) k (List.mem_range.mpr (by omega))
  simp only [compara,Bool.or_eq_true,decide_eq_true_eq] at g
  rw [show 2^i=2^j*2^(i-j) by rw [←Nat.pow_add,Nat.add_sub_of_le a],
    Nat.mul_left_comm _ (2^j),Nat.mul_left_comm 459 (2^j)] at f
  have := Nat.le_of_mul_le_mul_left f (Nat.two_pow_pos _)
  rw [show 2^i=2^j*2^(i-j) by rw [←Nat.pow_add,Nat.add_sub_of_le a],
    Nat.mul_left_comm _ (2^j),Nat.mul_left_comm 88 (2^j)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem pendienteFisica {A B D b W n x : Nat} (hn : 0<n) (hd : 0<D)
    (d : D*b=W*A) (p : A*n≤B*x) (c : 512*W*x≤459*D*n) : 512*b≤459*B := by
  apply Nat.le_of_mul_le_mul_right _ hn
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    _ = 512*(D*b)*n := by ac_rfl
    _ = 512*W*(A*n) := by rw [d]; ac_rfl
    _ ≤ 512*W*(B*x) := Nat.mul_le_mul_left _ p
    _ = B*(512*W*x) := by ac_rfl
    _ ≤ B*(459*D*n) := Nat.mul_le_mul_left _ c
    _ = _ := by ac_rfl

theorem afinar {r B b m i : Nat} (hb : 0<B) (hr : 0<r) (c : 512*b≤459*B)
    (v : (3*r-i)*(B*m)≤3*r*(b*r))
    (f : (1000000*i<r) ∨ (25000*i<r ∧ 100*b≤88*B)) :
    1000000*m<896485*r := by
  have ancho : 3000000*r*b < 896485*(3*r-i)*B := by
    rcases f with t|⟨t,k⟩
    · have a := Nat.mul_le_mul_left r c
      have y := Nat.mul_lt_mul_of_pos_right (show 2999999*r<1000000*(3*r-i) by omega) hb
      have h := Nat.mul_pos hr hb
      rw [Nat.mul_left_comm r 512,Nat.mul_left_comm r 459] at a
      rw [Nat.mul_assoc,Nat.mul_assoc 1000000] at y
      rw [Nat.mul_assoc,Nat.mul_assoc 896485]
      omega
    have a := Nat.mul_le_mul_left r k
    have y := Nat.mul_lt_mul_of_pos_right (show 74999*r<25000*(3*r-i) by omega) hb
    have h := Nat.mul_pos hr hb
    rw [Nat.mul_left_comm r 100,Nat.mul_left_comm r 88] at a
    rw [Nat.mul_assoc,Nat.mul_assoc 25000] at y
    rw [Nat.mul_assoc,Nat.mul_assoc 896485]
    omega
  have q : i<3*r := by omega
  apply (Nat.mul_lt_mul_left (Nat.mul_pos (Nat.sub_pos_of_lt q) hb)).mp
  calc
    _ = 1000000*((3*r-i)*(B*m)) := by ac_rfl
    _ ≤ 1000000*(3*r*(b*r)) := Nat.mul_le_mul_left _ v
    _ = 3000000*r*b*r := by rw [show 3000000=1000000*3 by decide]; ac_rfl
    _ < 896485*(3*r-i)*B*r := Nat.mul_lt_mul_of_pos_right ancho hr
    _ = _ := by ac_rfl


theorem primera {n h i J : Nat} (hn : 0<n) (l : Llega n n (n+1) 0 0 h)
    (a : i≤h) (c : 4≤J) (d : J≤15) (v : Visita n i J)
    (e : ∀ j<i, ¬Visita n j J) :
    ∃ j m b, j≤J ∧ j≤i ∧ 0<m ∧ m<n%2^i ∧ 0<b ∧ 512*b≤459*2^i ∧
      (3*(n%2^i)-i)*(2^i*m)≤3*(n%2^i)*(b*(n%2^i)) ∧
      ∀ t, 1000000*(m+b*t)<896485*(n%2^i+2^i*t) ∧
        iterar j (m+b*t)=iterar i (n%2^i+2^i*t) := by
  obtain ⟨j,hj,ji,u,_,un,eq,_,cinco,lim⟩ := Fisica.primera hn l a c d v e
  have r := (residuo hn l).2.1
  have pos : 21≤i := Nat.le_of_not_lt fun hi =>
    (Nat.not_le_of_lt un) (primeras r (by omega) j (by omega) u eq)
  have t := Escala.minimo r pos
  have s : ∀ k≤i, n%2^i≤iterar k (n%2^i) :=
    fun k hk => suelo hn hk (l.1 k (by omega)).1
  have x := s i (Nat.le_refl i)
  have p := (levantar (n:=n) (i:=21)).2
  rw [show 2^21=2097152 by decide,r,show peso 21 1989627=14 by decide] at p
  have pa : peso j u≤peso i n := by
    have := pesoCrece (n:=n) pos
    have := pesoMax j u
    omega
  let L := 3^(peso i n-peso j u)
  have aj : 3^peso j u*L=3^peso i n := by
    unfold L; rw [←Nat.pow_add,Nat.add_sub_of_le pa]
  have fac : 3^peso j u*(2^j*L)=2^j*3^peso i n := by
    rw [Nat.mul_left_comm,aj]
  have g := pendienteFisica hn (Nat.pow_pos (by decide)) fac (pendiente n i) lim
  have bas := levantar (n:=n) (i:=i)
  obtain ⟨m,m0,pm,hm,lev⟩ := inversa (u:=u) (L:=L) (t:=n/2^i) cinco (Nat.le_trans t x)
    rfl (by rw [aj,eq]; exact bas.1)
  have hi := pendiente m j
  rw [hm,pm] at hi
  have co := costo s
  rw [←bas.2] at co
  have z := barato fac (Nat.pow_pos (by decide)) co hi
  have fina : 1000000*m<896485*(n%2^i) := by
    refine afinar (Nat.two_pow_pos _) (by omega) g z ?_
    by_cases cortaFecha : 72<i
    · exact .inl (VentanaLarga.millon hn l a c d v e cortaFecha)
    exact .inr ⟨VentanaLarga.comun hn l a c d v e,
      corta ji (by omega) (Nat.le_trans (Nat.sub_le _ _) (pesoMax i n)) g⟩
  refine ⟨j,m,2^j*L,hj,ji,m0,by omega,Nat.mul_pos (Nat.two_pow_pos _)
    (Nat.pow_pos (by decide)),g,z,?_⟩
  intro w
  constructor
  · have := Nat.mul_le_mul_right w g
    rw [Nat.mul_assoc,Nat.mul_assoc 459] at this
    rw [Nat.mul_add,Nat.mul_add 896485]
    omega
  rw [lev,aj,(alzar i (n%2^i) w).1,bas.2]

#print axioms tabla
#print axioms afinar
#print axioms primera
end Franjas.Millones
