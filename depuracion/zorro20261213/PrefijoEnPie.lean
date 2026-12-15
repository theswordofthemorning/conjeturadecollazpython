/- Tras todo prefijo que conserva el origen por debajo de su órbita,
   una subclase admite un enlace a un menor con ventaja arbitraria. -/
import AntesDeBajar
import DirigirCifras
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
attribute [local irreducible] iterar peso T

def Firme (r h : Nat) : Prop :=
  ∀ t j, j≤h → r+9*2^h*t≤iterar j (r+9*2^h*t)

theorem esperaFirme {n H : Nat} (p : 0<n) (e : Firme n H) (v : Directa n H) :
    Adelanto n H := by
  intro K
  obtain ⟨i,b,u⟩ := elegirCifra (iterar H n+1) 0 (3^(peso H n+2)) K (imparTres _)
  refine ⟨i,b,?_⟩
  intro z N
  refine ⟨subeF p v _,?_⟩
  intro j l
  by_cases h : j≤H
  · exact e _ j h
  have d : 2^K ∣ iterar H N+1 := by
    unfold N
    rw [(alzarNueve H n _).1,Nat.add_right_comm]
    exact Nat.dvd_of_mod_eq_zero (by rw [u,Nat.zero_mod])
  rw [show j=H+(j-H) by omega,Salidas.sumar]
  exact Nat.le_trans (e _ H (Nat.le_refl H)) (noBajaRacha d (by omega))

theorem reservaRacha {x s L q : Nat} (hu : x+1=2^s*q) (a : 2*L≤s) :
    2^L*x≤iterar s x := by
  have aux (n : Nat) (hn : 2*L≤n) : 2^L*2^n≤3^n := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul,←Nat.mul_assoc,←Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  have b := Nat.mul_le_mul_right q (aux s a)
  have c := unos hu
  rw [Nat.mul_assoc,←hu,Nat.mul_succ] at b
  have := Nat.two_pow_pos L
  omega

theorem firmeRacha {n h s L q : Nat} (u : ∀ j, j≤h → n≤iterar j n)
    (hu : iterar h n+1=2^s*q) (a : 2*L≤s) :
    ∀ j, j≤h+s+L → n≤iterar j n := by
  intro j l
  by_cases b : j≤h
  · exact u j b
  rw [show j=h+(j-h) by omega,Salidas.sumar]
  apply Nat.le_trans (u h (Nat.le_refl _))
  by_cases c : j-h≤s
  · exact noBajaRacha (K:=s) ⟨q,hu⟩ c
  let i := j-h-s
  rw [show j-h=s+i by unfold i; omega,Salidas.sumar]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
  have t : i≤L := by unfold i; omega
  have f := Nat.mul_le_mul_right (iterar h n) (Nat.pow_le_pow_right (n:=2) (by decide) t)
  have g := Vigentes.pendiente i (iterar s (iterar h n))
  exact Nat.le_trans f (Nat.le_trans (reservaRacha hu a)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3))) g))

theorem cortaVisitante {h n m : Nat} (hh : 0<h)
    (a : iterar h n+1=2^h*(m+1)) : m<n := by
  have v := techo h n
  rw [a,←Nat.mul_assoc,←Nat.mul_pow] at v
  have p := Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_left (by decide : 3<2*2) (show h≠0 by omega)) (Nat.succ_pos n)
  have := (Nat.mul_lt_mul_left (Nat.pow_pos (by decide : 0<2*2))).mp (Nat.lt_of_le_of_lt v p)
  omega

theorem dirigeVecino {h a b c : Nat} (u : b+1=3^h*(a+1)) (o : c%2=1) :
    Dirigir.Unir (8*h+4) a b (3^h) c := by
  have q := Nat.pow_le_pow_left (by decide : 3≤2^2) h
  rw [←Nat.pow_mul] at q
  have e : Dirigir.Cerca (2^(2*h+1)) (3^h) a b := by
    unfold Dirigir.Cerca
    rw [Nat.pow_succ]
    rw [Nat.mul_succ] at u
    have := Nat.pow_pos (n:=h) (by decide : 0<3)
    constructor <;> omega
  exact Dirigir.ampliar (Dirigir.dirigirCifras _ _ _ _ _ o e) (by omega)

theorem desplazarOrigen (n h s t : Nat) :
    n+9*2^(h+s)*t=n+9*2^h*(2^s*t) := by
  rw [Nat.pow_add]; ac_rfl

theorem rachaEnClase {h s n q : Nat} (v : iterar h n+1=2^s*q) (t : Nat) :
    iterar h (n+9*2^(h+s)*t)+1=2^s*(q+3^(peso h n+2)*t) := by
  rw [desplazarOrigen,(alzarNueve h n _).1,Nat.add_right_comm,v,Nat.mul_add,
      Nat.mul_left_comm (2^s) (3^_)]

def Cabe (r h k : Nat) : Prop := ∀ t m,
  iterar h (r+9*2^h*t)+1=2^k*(m+1) → m<r+9*2^h*t

def JuntaNivel (k L : Nat) : Prop := ∀ a b c, b+1=3^k*(a+1) → c%2=1 →
  Dirigir.Unir L a b (3^k) c

theorem desplazaCabe {r h k : Nat} (c : Cabe r h k) (u : Nat) :
    Cabe (r+9*2^h*u) h k := by
  intro t m
  rw [Nat.add_assoc r,←Nat.mul_add]
  exact c _ _

theorem cortarNivel {h k d L n q : Nat} (cabe : Cabe n h k)
    (junta : JuntaNivel k L) (hd : 0<d)
    (v : iterar h n+1=2^(k+d)*q) :
    ∃ l w, l≤L ∧ w<2^l ∧
      Directa (n+9*2^(h+(k+d))*w) (h+(k+d)+l) := by
  let s := k+d
  let C := 3^(peso h n+2)
  let m := 2^d*q-1
  let a := 3^d*q-1
  let b := 3^s*q-1
  have pq : 0<q := by
    by_cases e : 0<q
    · exact e
    rw [show q=0 by omega,Nat.mul_zero] at v
    omega
  have inicio (i : Nat) : 0<3^i*q := Nat.mul_pos (Nat.pow_pos (by decide)) pq
  have ha : a+1=3^d*q := Nat.sub_add_cancel (inicio _)
  have hb : b+1=3^s*q := Nat.sub_add_cancel (inicio _)
  have pm : 2≤2^d*q := by
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (n:=2) (by decide) hd) pq
    simpa using this
  have hm : m+1=2^d*q := Nat.sub_add_cancel (by omega)
  have u : b+1=3^k*(a+1) := by rw [ha,hb,←Nat.mul_assoc,←Nat.pow_add]
  obtain ⟨l,w,hl,hw,union⟩ := junta a b (3^d*C) u (by
    rw [Nat.mul_mod,imparTres,show C%2=1 from imparTres _])
  let N (z : Nat) := n+9*2^(h+s)*z
  let M (z : Nat) := m+2^d*(C*z)
  have menor (z : Nat) : M z<N z := by
    unfold N
    rw [desplazarOrigen n h s]
    apply cabe
    rw [←desplazarOrigen n h s]
    unfold M
    rw [rachaEnClase v,Nat.add_right_comm m _ 1,hm,Nat.pow_add,←Nat.mul_add (2^d),Nat.mul_assoc]
  have salida (z : Nat) : iterar (h+s) (N z)=b+3^k*(3^d*C)*z := by
    have g := unos (rachaEnClase v z)
    rw [Nat.mul_add] at g
    rw [Salidas.sumar]
    rw [show 3^k*(3^d*C)*z=3^k*3^d*(C*z) by ac_rfl,←Nat.pow_add]
    unfold s at hb
    rw [←hb] at g
    unfold N C s
    omega
  have visita (z : Nat) : iterar d (M z)=a+3^d*C*z := by
    have f : M z+1=2^d*(q+C*z) := by
      unfold M
      rw [Nat.add_right_comm m _ 1,hm,Nat.mul_add]
    have g := unos f
    rw [Nat.mul_add,←Nat.mul_assoc] at g
    omega
  have ajuste (t : Nat) : M w+2^d*C*2^l*t=M (w+2^l*t) := by
    unfold M
    rw [Nat.mul_add C w,Nat.mul_add (2^d)]
    ac_rfl
  refine ⟨l,w,hl,hw,M w,2^d*C*2^l,d+l,?_,?_⟩
  · intro t
    rw [ajuste,desplazarOrigen (n+_) (h+s) l,Nat.add_assoc n,←Nat.mul_add]
    exact menor _
  intro t
  rw [ajuste,desplazarOrigen (n+_) (h+s) l, Nat.add_assoc n,←Nat.mul_add,
      Salidas.sumar,Salidas.sumar (h+s) l,visita]
  exact (union t).trans (congrArg (iterar l) (salida _).symm)

theorem tomarRacha (r h s : Nat) :
    ∃ i q, i<2^s ∧ iterar h (r+9*2^h*i)+1=2^s*q := by
  obtain ⟨i,c,e⟩ := elegirCifra (iterar h r+1) 0 (3^(peso h r+2)) s (imparTres _)
  have d : 2^s ∣ iterar h (r+9*2^h*i)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [(alzarNueve h r _).1,Nat.add_right_comm]
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_mod] using e 0
  obtain ⟨q,v⟩ := d
  exact ⟨i,q,c,v⟩

theorem alargarFirme {r h s u q l : Nat} (e : Firme r h) (b : 2*l≤s)
    (v : iterar h (r+9*2^h*u)+1=2^s*q) (w : Nat) :
    Firme (r+9*2^h*u+9*2^(h+s)*w) (h+s+l) := by
  intro t
  rw [desplazarOrigen (_+_) (h+s) l, Nat.add_assoc (r+_),←Nat.mul_add]
  apply firmeRacha _ (rachaEnClase v _) b
  rw [desplazarOrigen (r+_) h s,Nat.add_assoc r,←Nat.mul_add]
  exact e _

theorem segunNivel {h r k L : Nat} (p : 0<r) (e : Firme r h)
    (c : Cabe r h k) (j : JuntaNivel k L) (b : k<2*L) :
    ∃ H i, h≤H ∧ H≤h+3*L ∧ i<2^(H-h) ∧ Adelanto (r+9*2^h*i) H := by
  let d := 2*L-k
  let s := k+d
  obtain ⟨u,q,hu,v⟩ := tomarRacha r h s
  obtain ⟨l,w,hl,hw,a⟩ := cortarNivel (d:=d) (desplazaCabe c u) j (by unfold d; omega) v
  have hk : 2*l≤s := by unfold s d; omega
  have f := esperaFirme (by omega) (alargarFirme e hk v w) a
  refine ⟨h+s+l,u+2^s*w,by omega,by unfold s d; omega,?_,?_⟩
  · rw [show h+s+l-h=s+l by omega,Nat.pow_add 2 s l]
    have t := Nat.mul_le_mul_left (2^s) (show w+1≤2^l by omega)
    rw [Nat.mul_succ] at t
    omega
  rw [desplazarOrigen (r+_) h s,Nat.add_assoc r,←Nat.mul_add] at f
  exact f

theorem segunAltura {h r k : Nat} (p : 0<r) (e : Firme r h) (c : Cabe r h k) :
    ∃ H i, h≤H ∧ H≤h+24*k+12 ∧ i<2^(H-h) ∧ Adelanto (r+9*2^h*i) H := by
  rw [show h+24*k+12=h+3*(8*k+4) by omega]
  exact segunNivel p e c (fun _ _ _ => dirigeVecino) (by omega)

theorem todoPrefijo {h r : Nat} (hh : 0<h) (p : 0<r) (e : Firme r h) :
    ∃ H i, h≤H ∧ H≤25*h+12 ∧ i<2^(H-h) ∧ Adelanto (r+9*2^h*i) H := by
  rw [show 25*h+12=h+24*h+12 by omega]
  exact segunAltura p e (fun _ _ => cortaVisitante hh)

#print axioms esperaFirme
#print axioms reservaRacha
#print axioms dirigeVecino
#print axioms cortarNivel
#print axioms todoPrefijo
end RamaImpar
