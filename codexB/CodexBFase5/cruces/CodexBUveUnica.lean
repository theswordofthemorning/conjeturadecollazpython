import CodexBUltimaUve

/- Codex B · La última recta de V se puede identificar entre
   todas las visitas dirigidas a progresiones de V. Ninguna
   otra se visita uniformemente en fecha posterior o igual. -/
namespace CodexBUveUnica
open Salidas Reinicios IgualdadIdentitaria CodexBVertice CodexBDireccionPar
open CodexBPendientesImpares CodexBFormaReducida CodexBUveDeForma
open CodexBUltimaUve CodexBPendientePorCita CodexBReduccionClasica
attribute [local irreducible] T iterar peso camino
variable {x y a b z A B d e i n k m : ℕ}

theorem prueba (p : Odd a) (q : Odd b)
    (g : Fija x (2^d*a) (2*y) (2*(2^e*b)) k) : Prueba x a d y b e k := by
  have h := g (umbral x y (k+1))
  rw [mul_assoc 2,←mul_add] at h
  exact extrae p q le_rfl h

theorem unica (u : 0<A) (v : 0<B) (t : RectaV y B)
    (g : Fija x A y B k) (h : Fija x A y B m) : k=m := by
  have f := t.1
  unfold EsV at f
  obtain ⟨z,rfl⟩ := (show 2∣y by omega)
  obtain ⟨d,a,p,rfl⟩ := Nat.exists_eq_two_pow_mul_odd u.ne'
  obtain ⟨e,b,q,rfl⟩ := Nat.exists_eq_two_pow_mul_odd v.ne'
  cases e with
  | zero =>
    have r := t.2
    rw [pow_zero,one_mul] at r
    have := Nat.odd_iff.mp q;omega
  | succ e =>
    rw [pow_succ',mul_assoc] at g h
    exact CodexBDireccionPar.unica (prueba p q g) (prueba p q h)

theorem fija (u : 0<A) (v : 0<B) (t : RectaV y B) :
    Visita x A y B ↔ ∃! k, Fija x A y B k := by
  constructor
  · intro s
    obtain ⟨d,a,p,rfl⟩ := Nat.exists_eq_two_pow_mul_odd u.ne'
    obtain ⟨e,b,q,rfl⟩ := Nat.exists_eq_two_pow_mul_odd v.ne'
    obtain ⟨k,h,_⟩ := (forzosa p q t s).2.2
    exact ⟨k,h,fun _ w=>unica u v t w h⟩
  rintro ⟨k,h,_⟩
  exact ⟨k,fun N=>⟨N,le_rfl,k,le_rfl,h N⟩⟩

theorem ultima (p : Odd a) (v : 0<B) (t : RectaV y B)
    (g : Fija x (2^d*a) y B k) :
    k≤fecha d x ∧ (k=fecha d x → uve d x a=(y,B)) := by
  have u : 0<2^d*a := Nat.mul_pos (by positivity) (by have := Nat.odd_iff.mp p;omega)
  obtain ⟨e,b,q,rfl⟩ := Nat.exists_eq_two_pow_mul_odd v.ne'
  obtain ⟨r,_,m,h,_,l⟩ := forzosa p q t (d:=d) (x:=x) ⟨k,fun N=>⟨N,le_rfl,k,le_rfl,g N⟩⟩
  have w := unica u v t h g
  refine ⟨w ▸ l,?_⟩
  rintro rfl
  exact Prod.ext (dos_puntos (salida r).2 g).1 (dos_puntos (salida r).2 g).2

theorem misma (p : Odd a) (q : Odd b) (g : RectaV x (2^d*a)) (h : RectaV y (2^e*b)) :
    Clasica x (2^d*a) y (2^e*b) ↔ uve d x a=uve e y b := by
  constructor
  · intro v
    rw [clasica p q] at v
    rw [uve,uve,v]
  intro v
  have t := (salida (admite p g)).2
  have s := (salida (admite q h)).2
  rw [v] at t
  exact ⟨max (fecha d x) (fecha e y),fun n=>⟨_,le_max_left _ _,_,le_max_right _ _,
    (t n).trans (s n).symm⟩⟩

theorem orden (u : 0<A) (v : 0<B) (g : RectaV x A) (h : RectaV y B)
    (s : Visita x A y B) (t : Visita y B x A) : x=y ∧ A=B := by
  obtain ⟨d,a,p,rfl⟩ := Nat.exists_eq_two_pow_mul_odd u.ne'
  obtain ⟨e,b,q,rfl⟩ := Nat.exists_eq_two_pow_mul_odd v.ne'
  obtain ⟨i,f,w,_⟩ := (forzosa p q h s).2.2
  obtain ⟨j,_,r,_⟩ := (forzosa q p g t).2.2
  rw [show i=0 by omega] at f
  exact dos_puntos (fun n=>by rw [camino]) f

end CodexBUveUnica
#print axioms CodexBUveUnica.unica
#print axioms CodexBUveUnica.fija
#print axioms CodexBUveUnica.ultima
#print axioms CodexBUveUnica.misma
#print axioms CodexBUveUnica.orden

