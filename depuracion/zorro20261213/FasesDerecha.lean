/- Las tres reuniones de L para el prefijo de SalidaCruce. -/
import SalidaCruce
namespace FasesDerecha
open Salidas Copa CruceSiete RelevoSiete
open TresUnos (trasladar peso)

def Cierra (m h u : Nat) :=
  iterar h (9*L m+7)=u ∧ iterar h (81*L m+64)=u

-- La igualdad en los centros se propaga por los pesos en ambos lados.
theorem elevar {a b n h z c : Nat} (x : iterar h a=z) (y : iterar h b=z)
    (i : 3^(peso h a)*27=c) (j : 3^(peso h b)*243=c) :
    iterar h (a+2^h*(27*n))=z+c*n ∧ iterar h (b+2^h*(243*n))=z+c*n := by
  rw [trasladar,trasladar,x,y,← Nat.mul_assoc (3^(peso h a)),
      ← Nat.mul_assoc (3^(peso h b)),i,j]
  exact ⟨rfl,rfl⟩

def Fila (a i r b : Nat) : Prop :=
    let m := 2^(a-6)*r
    Cierra m (a+1+i) b ∧
    3^(peso (a+1+i) (9*L m+7))*27=3^(a+1) ∧
    3^(peso (a+1+i) (81*L m+64))*243=3^(a+1) ∧
    3^(a+1)*r+1=2^i*b ∧ r<2^i ∧ 0<r ∧ 6≤a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem tabla : Fila 22 11 1693 77824414919 ∧
    Fila 51 27 4051215 195020674659784415876372 ∧
    Fila 54 29 150045 48755168664946103969093 := by
  unfold Fila Cierra
  decide +kernel

theorem residuo {a i r b w : Nat} (f : Fila a i r b) (e : 2^i ∣ 3^(a+1)*w+1) :
    ∃ n, w=r+2^i*n := by
  obtain ⟨_,_,_,q,hr,_,_⟩ := f
  obtain ⟨l,hl⟩ := e
  have le : r≤w := by
    by_cases h : r≤w
    · exact h
    have c := Nat.Coprime.pow (a+1) i (by decide : Nat.Coprime 3 2)
    have dv : 2^i ∣ 3^(a+1)*(r-w) := by
      refine ⟨b-l,?_⟩
      rw [Nat.mul_sub,Nat.mul_sub]
      omega
    have p := c.symm.dvd_of_dvd_mul_left dv
    have := Nat.le_of_dvd (by omega : 0<r-w) p
    omega
  have dv : 2^i ∣ 3^(a+1)*(w-r) := by
    refine ⟨l-b,?_⟩
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  obtain ⟨n,hn⟩ := (Nat.Coprime.pow i (a+1) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left dv
  exact ⟨n,by omega⟩

theorem fases {a i r b w : Nat} (f : Fila a i r b) (e : 2^i ∣ 3^(a+1)*w+1) :
    Cierra (2^(a-6)*w) (a+1+i) ((3^(a+1)*w+1)/2^i) := by
  obtain ⟨n,rfl⟩ := residuo f e
  obtain ⟨⟨x,y⟩,p,q,u,_,hr,ha⟩ := f
  have iz := elevar (n:=n) x y p q
  have z : (3^(a+1)*(r+2^i*n)+1)/2^i=b+3^(a+1)*n := by
    rw [Nat.mul_add, Nat.mul_left_comm (3^(a+1)) (2^i),
      Nat.add_right_comm, u, ← Nat.mul_add,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  have v : 2^(a+1+i)=128*(2^(a-6)*2^i) := by
    rw [Nat.pow_add,show a+1=7+(a-6) by omega,Nat.pow_add,Nat.mul_assoc]
  have g := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=a-6)) hr
  unfold Cierra L
  unfold L at iz
  rw [z, Nat.mul_add (2^(a-6)), ← Nat.mul_assoc (2^(a-6)) (2^i)]
  have factor (k : Nat) : 2^(a+1+i)*(k*n)=128*(k*((2^(a-6)*2^i)*n)) := by
    rw [v,Nat.mul_assoc 128,Nat.mul_left_comm (2^(a-6)*2^i)]
  rw [factor 27, factor 243] at iz
  constructor
  · refine Eq.trans (congrArg (iterar (a+1+i)) ?_) iz.1
    omega
  · refine Eq.trans (congrArg (iterar (a+1+i)) ?_) iz.2
    omega

theorem transporte {t d a i r b v : Nat}
    (f : Fila a i r b) (ha : 6≤a)
    (z : 9*t+8=2^(d+a+1)*v) (e : 2^i ∣ 3^(d+a+1)*v+1) :
    let m := 2^(a-6)*(3^d*v)
    Cierra m (a+1+i) ((3^(d+a+1)*v+1)/2^i) ∧ (Par (K m) ↔ Par t) := by
  rw [show d+a+1=a+1+d by omega,Nat.pow_add,Nat.mul_assoc] at e ⊢
  have h := fases f e
  have ir : Ruta t d (2^(a-6)*(3^d*v)) := by
    refine ⟨2^(a-6)*v,?_,Nat.mul_left_comm _ _ _⟩
    rw [z,show d+a+1=d+(7+(a-6)) by omega,Nat.pow_add,Nat.pow_add 2 7,
        Nat.mul_assoc,Nat.mul_assoc]
  have l : Par (L (2^(a-6)*(3^d*v))) := ⟨_,_,h.1.trans h.2.symm⟩
  have j := consultas ir
  exact ⟨h,fun k => j.1 k l,fun p => j.2.1 p l⟩

#print axioms tabla
#print axioms fases
#print axioms transporte

-- Magnitudes con signo en el denominador común 3^(e+1), donde e cuenta
-- las entradas pares de la vuelta de −17. El signo inicial es positivo.
def centro (b c : Int) : Int := if c%2=0 then c/2 else (3*c-b)/2

-- Primer empate simultáneo de pendiente y centro en 0..n.
def buscar : Nat → Int → Int → Int → Int → Option Nat
  | 0, _, y, z, j => if j=0 && y=z then some 0 else none
  | n+1, b, y, z, j =>
      if j=0 && y=z then some 0 else
      (buscar n b (centro b y) (centro b z) (j+y%2-z%2)).map Nat.succ

def prueba (a : Nat) : Bool :=
  let (g,e) := SalidaCruce.fase a
  let b : Int := 3^(e+1)
  let z := b*g+81
  let esperado := match a with
    | 22 => some 11
    | 51 => some 27
    | 54 => some 29
    | _ => none
  buscar 30 b (2*b) z ((e:Int)-3) == none &&
  buscar 30 b (4*3^e) z ((e:Int)-4) == esperado

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem lista : (List.range 93).all (fun k => prueba (k+6)) = true ∧
    SalidaCruce.fase 99=(17,36) := by decide +kernel

#print axioms lista
end FasesDerecha
