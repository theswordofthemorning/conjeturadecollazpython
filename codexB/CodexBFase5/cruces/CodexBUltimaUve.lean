import CodexBUveDeForma

/- Codex B · Orden de las V afines. Toda V alcanzable en
   parámetros arbitrariamente grandes con un plazo común se
   alcanza en una fecha fija. La última es única. -/
namespace CodexBUltimaUve
open Salidas Reinicios IgualdadIdentitaria CodexBVertice CodexBDireccionPar
open CodexBPendientesImpares CodexBFormaReducida CodexBUveDeForma
attribute [local irreducible] T iterar peso camino
variable {x y a b z A d e i n k m : ℕ}

def altura (d x : ℕ) := d+peso d x
def fecha (d x : ℕ) := altura d x-freno (iterar d x)
def uve (d x a : ℕ) := nombre (forma d x a).1 (forma d x a).2
def Fija (x A y B m : ℕ) := ∀ n, camino m (x+A*n)=y+B*n

theorem balance (h : Prueba x a d y b e k) :
    forma d x a=forma (e+1) (2*y) b ∧
    altura d x=k+altura (e+1) (2*y) ∧ e+1≤d := by
  obtain ⟨i,p,s,u,v,t⟩ := h
  have r : T (2*y)=y := by rw [T,ite_eq_left (by omega)];omega
  rw [←s,altura,altura,forma,forma,Prod.mk.injEq,
    show iterar (e+1) (2*y)=iterar e (T (2*y)) by rw [iterar],
    show peso (e+1) (2*y)=(2*y)%2+peso e (T (2*y)) by rw [peso],r,
    show (2*y)%2=0 by omega,zero_add,sumar,Cota.sumaPeso,u,pow_add,
    mul_comm (3^peso i x),mul_assoc,v]
  exact ⟨⟨rfl,rfl⟩,by omega,by omega⟩

theorem igual (p : Odd a) (q : Odd b) (h : RectaV y (2^e*b))
    (t : Visita x (2^d*a) y (2^e*b)) :
    ∃ k, Fija x (2^d*a) y (2^e*b) k ∧ forma d x a=forma e y b ∧
    altura d x=k+altura e y ∧ e≤d := by
  have v := h.1
  unfold EsV at v
  obtain ⟨z,rfl⟩ := (show 2∣y by omega)
  cases e with
  | zero =>
    have u := h.2
    have := Nat.odd_iff.mp q
    rw [pow_zero,one_mul] at u
    omega
  | succ e =>
    rw [pow_succ',mul_assoc] at t
    obtain ⟨k,g,_⟩ := (CodexBDireccionPar.exacta p q).mp t
    refine ⟨k,?_,balance g⟩
    intro n
    rw [todas g,pow_succ'];ring

theorem salida (h : Admite x a d) :
    RectaV (uve d x a).1 (uve d x a).2 ∧
    Fija x (2^d*a) (uve d x a).1 (uve d x a).2 (fecha d x) := by
  refine ⟨esV h.1 h.2.1,?_⟩
  intro n
  simp only [uve,nombre,forma,fecha,altura]
  rw [ultimo h,mul_add,mul_assoc (2^freno _) (3^_*a)]

theorem forzosa (p : Odd a) (q : Odd b) (h : RectaV y (2^e*b))
    (t : Visita x (2^d*a) y (2^e*b)) :
    Admite x a d ∧ uve d x a=uve e y b ∧
    ∃ k, Fija x (2^d*a) y (2^e*b) k ∧ fecha d x=k+fecha e y ∧ k≤fecha d x := by
  obtain ⟨k,g,v,u,l⟩ := igual p q h t
  have z := admite q h
  have f : iterar d x=iterar e y := congrArg Prod.fst v
  have m : freno (iterar e y)≤e := z.2.2
  refine ⟨?_,by rw [uve,uve,v],k,g,?_,?_⟩
  · rw [Admite,v]
    exact ⟨z.1,z.2.1,m.trans l⟩
  · rw [fecha,fecha,f,u]
    unfold altura at *;omega
  rw [fecha,f,u]
  unfold altura at *;omega

theorem dos_puntos (t : Fija x A y b k) (u : Fija x A z a k) : y=z ∧ b=a := by
  have p := (t 0).symm.trans (u 0)
  have q := (t 1).symm.trans (u 1)
  simp only [mul_zero,mul_one,add_zero] at p q
  omega

theorem existe (p : Odd a) :
    Admite x a d ↔ ∃ y B, 0<B ∧ RectaV y B ∧ Visita x (2^d*a) y B := by
  constructor
  · intro h
    obtain ⟨g,t⟩ := salida h
    have l : 0<a := by have := Nat.odd_iff.mp p;omega
    exact ⟨_,_,by simp only [uve,nombre,forma];positivity,g,
      fecha d x,fun M=>⟨M,le_rfl,_,le_rfl,t M⟩⟩
  rintro ⟨y,B,q,h,v⟩
  obtain ⟨e,b,r,rfl⟩ := Nat.exists_eq_two_pow_mul_odd q.ne'
  exact (forzosa p r h v).1

end CodexBUltimaUve
#print axioms CodexBUltimaUve.balance
#print axioms CodexBUltimaUve.igual
#print axioms CodexBUltimaUve.salida
#print axioms CodexBUltimaUve.forzosa
#print axioms CodexBUltimaUve.dos_puntos
#print axioms CodexBUltimaUve.existe

