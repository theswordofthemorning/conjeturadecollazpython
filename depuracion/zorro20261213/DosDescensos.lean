/- Tritonas. Inducción simultánea para las preguntas de pareja y los
   enteros positivos. A igual rango se resuelven primero las parejas. -/
import DescensoMarcas
namespace TresMarcas.Treinta.Doble
open IgualdadIdentitaria Salidas QuinceMenos Intercambios Orden

def Valida (z : Nat) (a : Clase) := 0<z ∧ Entrada z ∧ admite a z ∧ Imagen z
def rango (z : Nat) (a : Clase) := costes a*(z+1)

def Cae (K H r x : Nat) :=
  ∃ i≤H, K*(iterar i x+1)<r

def Dos (K H r x : Nat) := Cae K H r x ∧ Cae K H r (3*x+2)

def Interior (K H x : Nat) :=
  Queda Filas costes x ∧
    ∃ z a, Valida z a ∧ Mueve z x ∧ ¬Dos K H (rango z a) x

def Acceso (r x : Nat) :=
  ∃ w b, Valida w b ∧ rango w b ≤ r ∧
    (Mueve w x ∨ ∃ y, Filas x y ∧ Mueve y w)

def Exterior (K D x : Nat) :=
  ∃ k a, x+1=3^k*a ∧ a%3≠0 ∧ ¬Acceso (K*(2^(k+1)*a)) x ∧
    ∀ i≤D, 2^(k+1)*a ≤ iterar i (3*x+2)+1

def Pedido (K D H : Nat) :=
  ∀ x, 0<x → x%4=0 → 3 ∣ x+1 → Interior K H x ∨ Exterior K D x → P x

def Pares (r : Nat) :=
  ∀ z a, Valida z a → rango z a ≤ r → P z

def Enteros (K r : Nat) :=
  ∀ n, 0<n → K*(n+1) ≤ r → Identicos n 1

theorem llegaBajo {K H r x : Nat} (h : ∀ t<r, Enteros K t)
    (hx : 0<x) (d : Cae K H r x) : Identicos x 1 := by
  obtain ⟨i,_,g⟩ := d
  exact identicos_trans (adelante i x) (h _ g _ (positivo i x hx) (by omega))

theorem parejas {K D H r : Nat} (h : Pedido K D H)
    (antes : ∀ t<r, Pares t ∧ Enteros K t) : Pares r := by
  intro z a v hr
  obtain ⟨hz,he,ha,im⟩ := v
  obtain ⟨j,q,x,az,ax,hx,par,dv,_,e⟩ := salida hz he
  apply e.mpr
  by_cases f : x%4=2
  · exact Intercambios.fusion f
  apply Classical.byContradiction
  intro np
  apply np
  apply h x hx (by omega) dv
  left
  refine ⟨?_,z,a,⟨hz,he,ha,im⟩,⟨j,q,az,ax⟩,?_⟩
  · intro y hf
    have eq := (llega hf dv).1
    refine ⟨fun p => np (eq.mpr (por_fusion p)),z,a,hz,he,ha,⟨j,q,az,ax⟩,?_⟩
    intro w b hw ew hb m
    change rango z a ≤ rango w b
    apply Nat.le_of_not_gt
    intro l
    have w' := (antes _ (Nat.lt_of_lt_of_le l hr)).1 w b ⟨hw,ew,hb,⟨x,y,hf,dv,m⟩⟩ (Nat.le_refl _)
    exact np (eq.mpr ((transporta m).mpr w'))
  · intro cae
    have baja : ∀ t<rango z a, Enteros K t := fun t lt => (antes t (by omega)).2
    exact np (identicos_trans (llegaBajo baja hx cae.1)
      (identicos_symm (llegaBajo baja (by omega) cae.2)))

theorem deAcceso {x r : Nat} (dv : 3 ∣ x+1) (p : Pares r) (a : Acceso r x) :
    P x := by
  obtain ⟨w,b,g,le,m⟩ := a
  have u := p w b g le
  rcases m with m|⟨y,f,m⟩
  · exact (transporta m).mp u
  exact (llega f dv).1.mpr ((transporta m).mpr u)

theorem menor {K D H n : Nat} (h : Pedido K D H)
    (p : Pares (K*(n+1))) (hn : 2≤n) :
    ∃ m, 0<m ∧ m<n ∧ Identicos n m := by
  by_cases hc : n%12=3 ∨ n%12=7
  case neg => exact ley_fuera_de_3_y_7 n hn (by omega) (by omega)
  let z := n/2
  have hz : 0<z := by unfold z; omega
  obtain ⟨s,q,x,az,_,ax,hx,par,eq⟩ := par_siguiente hz
  have q3 : q%3≠0 := by
    intro e
    obtain ⟨t,r⟩ := Nat.dvd_of_mod_eq_zero e
    rw [r,Nat.mul_left_comm] at az
    unfold z at az
    omega
  have dv : 3 ∣ x+1 := by
    cases s with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at az ax; unfold z at az; omega
    | succ i => rw [ax,Nat.pow_succ',Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
  have b := adelante 1 n
  rw [iterar,iterar,Salidas.paso (3*z+2) (by unfold z; omega)] at b
  by_cases g : P x
  · exact ⟨z,hz,by unfold z; omega,identicos_trans b (identicos_symm (eq.mpr g))⟩
  have hp : x%4=0 := by
    have t : x%4≠2 := fun v => g (Intercambios.fusion v)
    omega
  have e : n+1=2^(s+1)*q := by rw [Nat.pow_succ',Nat.mul_assoc,←az]; unfold z; omega
  have u := repetir vuelta1 (s+1) n q e
  rw [Nat.one_mul,Nat.pow_succ',Nat.mul_assoc,←ax] at u
  have nx := adelante (s+1) n
  rw [show iterar (s+1) n=3*x+2 by omega] at nx
  apply Classical.byContradiction
  intro neg
  apply g
  refine h x hx hp dv (Or.inr ⟨s,q,ax,q3,?_,?_⟩)
  · rw [←e]
    exact fun a => g (deAcceso dv p a)
  intro i _
  apply Nat.le_of_not_gt
  intro l
  exact neg ⟨_,positivo i (3*x+2) (by omega),by omega,identicos_trans nx (adelante i _)⟩

theorem simultanea {K D H : Nat} (hk : 0<K) (h : Pedido K D H) (r : Nat) :
    Pares r ∧ Enteros K r := by
  induction r using Nat.strongRecOn with
  | ind r antes =>
    have p := parejas h antes
    refine ⟨p,?_⟩
    intro n hn g
    by_cases e : n=1
    · subst n
      exact identicos_refl 1
    have pn : Pares (K*(n+1)) := fun z a v l => p z a v (Nat.le_trans l g)
    obtain ⟨m,hm,lt,u⟩ := menor h pn (by omega)
    have b : K*(m+1)<r := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) hk) g
    exact identicos_trans u ((antes _ b).2 m hm (Nat.le_refl _))

theorem reduccion {K : Nat} (hk : 0<K) (D H : Nat) :
    Collatz ↔ Pedido K D H := by
  constructor
  · intro g x hx _ _ _
    exact identicos_trans ((llega_a_1_iff _).mp (g x hx))
      (identicos_symm ((llega_a_1_iff _).mp (g (3*x+2) (by omega))))
  intro h n hn
  exact (llega_a_1_iff _).mpr ((simultanea hk h (K*(n+1))).2 n hn (Nat.le_refl _))

#print axioms parejas
#print axioms menor
#print axioms simultanea
#print axioms reduccion
end TresMarcas.Treinta.Doble
