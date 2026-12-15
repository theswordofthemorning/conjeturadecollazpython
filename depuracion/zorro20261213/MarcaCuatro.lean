/- Gatas y Ratón. Antes de una visita de un paso, el resto 2
   módulo tres fuerza una cota inferior de altura. -/
import MarcaCuatroDatos
namespace Franjas.Cuarta
open Salidas Reinicios AlturaVecinas Capas
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Estable (n x y p q : Nat) : Prop :=
  ∃ w ∈ filas, Figura w.z w.c x y p q ∧ x%81=w.t ∧ Dentro n x w.r ∧ 1000000*x≤w.tope*n

def incluye (v : Estado) (z c t : Nat) (b : Banda) (L : Nat) :=
  abarca v.toCasilla z c t b 0 && L≤v.tope

theorem ubicar {z c t n x y p q L : Nat} {r : Banda}
    (a : filas.any (fun w => incluye w z c t r L))
    (f : Figura z c x y p q) (b : x%81=t) (d : Dentro n x r) (s : 1000000*x≤L*n) :
    Estable n x y p q := by
  simp only [List.any_eq_true,incluye,abarca,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  obtain ⟨w,hw,⟨⟨⟨⟨⟨⟨hz,hc⟩,ht⟩,l⟩,u⟩,_⟩,tope⟩⟩ := a
  exact ⟨w,hw,by rw [hz,hc]; exact f,b.trans ht.symm,
    ⟨Nat.le_trans (Nat.mul_le_mul_right n l) d.1,
     Nat.le_trans d.2 (Nat.mul_le_mul_right n u)⟩,
    Nat.le_trans s (Nat.mul_le_mul_right n tope)⟩

def nuevoTope (z a L : Nat) :=
  min (if z=0 then 2833334 else 8500000) ((3^a*L+a+1)/2)

theorem avanzarTope {n x y u z c p q a L : Nat} (hn : 1000000≤n) (f : Figura z c u y p q)
    (m : Marco n u y) (i : Paso x u a) (s : 1000000*x≤L*n) : 1000000*u≤nuevoTope z a L*n := by
  have raw : 1000000*u≤(if z=0 then 2833334 else 8500000)*n := by
    unfold Figura Marco at *
    split at f <;> simp_all only [if_true,if_false] <;> omega
  unfold nuevoTope
  generalize (if z=0 then 2833334 else 8500000)=techo at raw ⊢
  rw [Nat.min_def]
  split
  · exact raw
  have e := Nat.mul_le_mul_right n (show 3^a*L+a≤(3^a*L+a+1)/2*2 by omega)
  rcases i with ⟨rfl,i⟩ | ⟨rfl,i⟩ <;>
    simp only [Nat.pow_zero,Nat.pow_one,Nat.one_mul,Nat.add_mul,Nat.mul_right_comm _ 2 n,
      Nat.mul_assoc 3 L n,Nat.add_zero] at e ⊢ <;> omega

def limitar (t : Nat) (r : Banda) : Banda :=
  if t%3=2 then (max 750 r.1,r.2) else r

def admitir (w : Estado) (a : Nat) : Bool :=
  let z := indice w.z w.c a
  let c := distancia w.z w.c a
  let t := cambio 4 w.t a
  let r := mover z a w.r
  let L := nuevoTope z a w.tope
  let b := limitar t r
  Una.fuera w.z w.c a || tapa z c r || corte 1 t r.2 || tapa z c b ||
    (z==0 && c==11 && t==47 && b.2≤761 && L≤1512821) ||
    (seguro 4 4 4 t b.1 a && filas.any fun v => incluye v z c t b L)

def valida (w : Estado) := w.z≤4 && 0<w.c && admitir w 0 && admitir w 1

set_option maxHeartbeats 90000000 in
theorem cierre : filas.all valida := by decide +kernel

theorem inicial : filas.any (fun w => incluye w 2 4 44 (1140,1141) 2282000) := by decide +kernel

theorem estrechar {n x t : Nat} {b : Banda} (m : Dentro n x b)
    (f : Sin 4 n x) (e : x%81=t) : Dentro n x (limitar t b) := by
  unfold limitar
  split
  · rename_i h
    have u := f 1 (by decide) ((2*x-1)/3) (by rw [iterar,iterar]; unfold T; split <;> omega)
    refine ⟨?_,m.2⟩
    simp only [Nat.max_def]
    split
    · exact m.1
    · omega
  exact m

def Final (n x y p q : Nat) :=
  Marca x y p q ∧ x%81=47 ∧ 1000000*x≤1512821*n

theorem paso {n x y p q h : Nat} (hn : 500≤n) (hn' : 1000000≤n)
    (l : Llega n x y p q (h+1)) (s : Estable n x y p q)
    (ant : Sin 4 n x) (corta : Sin 4 n (T x)) :
    Final n (T x) (T y) (p+x%2) (q+y%2) ∨
    Estable n (T x) (T y) (p+x%2) (q+y%2) ∧ Sin 5 n (T x) := by
  obtain ⟨w,hw,f,b,d,sup⟩ := s
  have g := List.all_eq_true.mp cierre w hw
  simp only [valida,Bool.and_eq_true,decide_eq_true_eq] at g
  have m : Marco n (T x) (T y) := l.1 1 (by omega)
  have f' := (forma g.1.1.1 g.1.1.2 f (marcha x) (marcha y) m).1
  have alto := avanzarTope hn' f' m (marcha x) sup
  have d' := cubre hn f' (marcha _) m d
  have a : admitir w (x%2) := by
    rcases Nat.mod_two_eq_zero_or_one x with u|u <;> rw [u]
    · exact g.1.2
    exact g.2
  have b' := modular (x:=x) (Or.inl rfl : 4=4 ∨ 4=8)
  change x%3^4=w.t at b
  rw [b] at b'
  have r := estrechar d' corta b'
  simp only [admitir,Una.dentroPaso f m,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at a
  rcases a with (((c|c)|c)|c)|⟨k,u⟩
  · exact (imposible hn (sellar hn f' d' c) (avanza l)).elim
  · rw [←b'] at c
    exact (termina (Or.inl rfl) (by decide : 1≤1) c d'.2
      (fun j hj => corta j (by omega))).elim
  · exact (imposible hn (sellar hn f' r c) (avanza l)).elim
  · obtain ⟨⟨⟨⟨ez,ec⟩,et⟩,_⟩,v⟩ := c
    rw [ez,ec] at f'
    simp only [Figura,↓reduceIte] at f'
    have t : T x%81=47 := b'.trans et
    exact .inl ⟨⟨f'.1,f'.2,by omega⟩,t,Nat.le_trans alto (Nat.mul_le_mul_right n v)⟩
  refine .inr ⟨Cuarta.ubicar u f' b' r alto,Capas.pasar ?_ ant⟩
  intro j hj u e v
  have rt : Resto 4 (cambio 4 w.t (x%2)) (T x) :=
    ⟨T x/3^4,by rw [←b',Nat.mod_add_div]⟩
  exact descarta k hn corta rt r.1 hj v e

#print axioms cierre
#print axioms paso

end Franjas.Cuarta
