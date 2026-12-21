import UnSigno

/- Se favorece a las rutas inversas con cifras aún desconocidas.
   Es una cota superior de lo que pueden descartar, en todos los
   levantamientos, y no una prueba de admisibilidad de un entero. -/
namespace ReservaSigno
open Salidas Reinicios

-- Testigo inverso en el destino. Los índices cuentan impares y pasos.
inductive Ruta : Nat → Nat → Nat → Prop where
  | vacia (z : Nat) : Ruta z 0 0
  | par {z p l : Nat} : Ruta (2*z) p l → Ruta z p (l+1)
  | impar {z p l : Nat} : z%3=2 → Ruta ((2*z-1)/3) p l → Ruta z (p+1) (l+1)

theorem longitud {z p l : Nat} (h : Ruta z p l) : p≤l := by
  induction h <;> omega

theorem final_peso (l y : Nat) : peso (l+1) y=peso l y+iterar l y%2 := by
  induction l generalizing y with
  | zero => simp [peso,iterar]
  | succ l ih =>
    change y%2+peso (l+1) (T y)=y%2+peso l (T y)+iterar l (T y)%2
    rw [ih,Nat.add_assoc]

theorem inversa (l y : Nat) : Ruta (iterar l y) (peso l y) l := by
  induction l with
  | zero => exact Ruta.vacia y
  | succ l ih =>
    rw [sumar l 1,final_peso]
    let z:=iterar l y
    change Ruta (T z) (peso l y+z%2) (l+1)
    change Ruta z _ l at ih
    rcases Nat.mod_two_eq_zero_or_one z with h|h
    · rw [h,Nat.add_zero]
      apply Ruta.par
      rw [show 2*T z=z by simp [T,h]; omega]
      exact ih
    rw [h]
    apply Ruta.impar
    · simp [T,h]
      omega
    rw [show (2*T z-1)/3=z by simp [T,h]; omega]
    exact ih

theorem congruencia {z u m : Nat} (h : z%3^(m+1)=u%3^(m+1)) (hz : z%3=2) :
    u%3=2 ∧ ((2*z-1)/3)%3^m=((2*u-1)/3)%3^m := by
  rw [Nat.pow_succ'] at h
  have t:=congrArg (· % 3) h
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_mod] at t
  have q:=congrArg (· / 3) h
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at q
  exact ⟨by omega, by
    rw [show (2*z-1)/3=2*(z/3)+1 by omega,show (2*u-1)/3=2*(u/3)+1 by omega,
        Nat.add_mod,Nat.add_mod (2*(u/3)),Nat.mul_mod,Nat.mul_mod 2 (u/3),q]⟩

theorem optimista {z p l m u a : Nat} (r : Ruta z p l)
    (h : z%3^m=u%3^m) (v : p≤m+a) :
    ∃ t d, Ruta u t d ∧ t≤m ∧
      7863*p+4961*d ≤ 7863*t+4961*l+(if t=m then 2902*a else 0) := by
  induction r generalizing u m with
  | vacia => exact ⟨0,0,Ruta.vacia u,by omega,by omega⟩
  | @par z p l r ih =>
    have q : 2*z%3^m=2*u%3^m := by rw [Nat.mul_mod,Nat.mul_mod 2 u,h]
    obtain ⟨t,d,b,c,e⟩:=ih q v
    exact ⟨t,d+1,Ruta.par b,c,by omega⟩
  | @impar z p l hz r ih =>
    cases m with
    | zero =>
      have := longitud r
      exact ⟨0,0,Ruta.vacia u,by omega,by simp; omega⟩
    | succ m =>
      obtain ⟨b,c⟩:=congruencia h hz
      obtain ⟨t,d,g,i,j⟩:=ih c (by omega)
      refine ⟨t+1,d+1,Ruta.impar b g,by omega,?_⟩
      simp only [Nat.succ.injEq]
      omega

#print axioms inversa
#print axioms congruencia
#print axioms optimista

-- Después de alcanzar el margen no se activa ningún control.
theorem inerte {s p l : Nat} (h : 57197<s) (b : p≤17) (d : p≤l) :
    7863*p+7863 < 4961*l+s := by omega

-- u indica resto 1. Al terminar la lista se exige marca limpia.
def libre : Bool → Nat → Nat → List Nat → Prop
  | _,f,s,[] => 57197<s ∧ f=0
  | u,f,s,b::v => 57197<s ∧ f≤2 ∧ b<2 ∧ (u=true → f≠b+1) ∧
      libre (!u && b==0) (if u then 0 else f) (s+7863*b-4961) v

def bloques : Nat → List Nat
  | 0 => []
  | n+1 => 1::1::0::bloques n

def inicio (u : Bool) (f : Nat) : List Nat :=
  if f=2 then (if u then [0] else [0,0]) else (if u then [1] else [0,1])

theorem cola (n : Nat) (u : Bool) {s : Nat} (hs : 57197<s) : libre u 0 s (bloques n) := by
  induction n generalizing s u with
  | zero => exact ⟨hs,rfl⟩
  | succ n ih =>
    rw [bloques]
    refine ⟨hs,by decide,by decide,fun _ => by decide,?_⟩
    simp only [ite_self]
    refine ⟨by omega,by decide,by decide,fun _ => by decide,?_⟩
    simp only [ite_self]
    refine ⟨by omega,by decide,by decide,fun _ => by decide,?_⟩
    simp only [ite_self]
    exact ih _ (by omega)

set_option maxRecDepth 8000 in
theorem limpia (n : Nat) (u : Bool) {s f : Nat} (hs : 68000<s) (hf : f≤2) :
    libre u f s (inicio u f ++ bloques n) := by
  cases u <;> by_cases h : f=2 <;>
    simp [inicio,h,libre,hf] <;> (repeat' apply And.intro) <;> first | omega | (apply cola; omega)

def lee : Nat → List Nat → Prop
  | _,[] => True
  | x,b::v => x%2=b ∧ lee (T x) v

theorem multiplicar (a r : Nat) (h : a%2=1) : (3^r*a)%2=1 := by
  induction r with
  | zero => simpa using h
  | succ r ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega

theorem palabra (v : List Nat) (h : ∀ b ∈ v, b<2)
    (x a : Nat) (ha : a%2=1) :
    ∃ r<2^v.length, ∀ q, lee (x+a*(r+2^v.length*q)) v := by
  induction v generalizing x a with
  | nil => exact ⟨0,by decide,fun _ => trivial⟩
  | cons b v ih =>
    have hb:=h b (by simp)
    let u:=(b+x)%2
    have he : (x+a*u)%2=b := by
      rw [Nat.add_mod,Nat.mul_mod,ha]
      unfold u
      omega
    obtain ⟨r,hr,d⟩:=ih (by intro b m; exact h b (by simp [m]))
      (T (x+a*u)) (3^((x+a*u)%2)*a) (multiplicar a _ ha)
    refine ⟨u+2*r,by rw [List.length_cons,Nat.pow_succ']; unfold u; omega,?_⟩
    intro q
    let t:=r+2^v.length*q
    have e : x+a*(u+2*r+2^(b::v).length*q) = x+a*u+2^(0+1)*(a*t) := by
      unfold t
      rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc 2 (2^_),Nat.add_assoc u,←Nat.mul_add,
        Nat.mul_add a,Nat.add_assoc x,Nat.mul_left_comm a 2]
    rw [e,lee,(bit _ 0 _).1,(bit _ 0 _).2,he,Nat.pow_zero,Nat.one_mul]
    refine ⟨rfl,?_⟩
    rw [←he,←Nat.mul_assoc]
    exact d q

theorem casilla {j x a : Nat} (ha : a%2=1) (v : List Nat) (h : ∀ b ∈ v, b<2) :
    ∃ r<2^v.length, ∀ q, lee (iterar j (x+2^j*a*(r+2^v.length*q))) v := by
  obtain ⟨r,u,e⟩:=palabra v h (iterar j x) (3^peso j x*a) (multiplicar a _ ha)
  exact ⟨r,u,fun q => by rw [Nat.mul_assoc,(alzar _ _ _).1,←Nat.mul_assoc]; exact e q⟩

#print axioms inerte
#print axioms limpia
#print axioms casilla

/- Las tres entradas son conteos externos. Se comprueba la cota
   resultante aun descontando todo el conjunto de parejas. -/
def previas : Nat := 9494558861423920207304452610167828805757999216988491795846600656339571375634999048040419037626471356906045
def netas : Nat := 9154767685277307044433422529503543002448658752746440677417735406211866075424031526237347593430379309300549
def robustas : Nat := 2668676181431100672411276177696686193310523185713941976123922439937790915152595407800500951015318097594767

theorem saldo (v : Nat) (h : robustas ≤ v+(previas-netas)) :
    121048569*2^373 < 10^15*v ∧
    113915389*(2^373*3^14) < 10^15*(v*(3^14-281852)) := by
  have p : robustas-(previas-netas) ≤ v := by omega
  constructor
  · exact Nat.lt_of_lt_of_le (by decide +kernel) (Nat.mul_le_mul_left _ p)
  exact Nat.lt_of_lt_of_le (by decide +kernel)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p))

#print axioms saldo
end ReservaSigno
