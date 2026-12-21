import CentroCima
import PrecioNatural

/- Un techo para los inicios que conservan precio da un plazo real
   para decidir todas las bandas en un entero, sin fijar tritos. -/
namespace UltimaAltura
open Salidas Reinicios PrecioLibre PrecioNatural BandasLibres

def agotada (D B : Nat) :=
    ∀ y, 0<y → y≤B → ¬alta D y

def margen (D X : Nat) :=
    ∀ i≤D, ∀ p : Nat, 3^p<2^i → 3^p*(X+i)<2^i*X

theorem acortar {d y j v x V : Nat} (e : iterar d y=V)
    (a : precio j v d (peso d y) x y) :
    ∃ n z, alta n z ∧ iterar n z=V ∧ precio j v n (peso n z) x z := by
  induction d using Nat.strongRecOn generalizing y with
  | ind d ih =>
    by_cases k : alta d y
    · exact ⟨d,y,k,e,a⟩
    unfold alta at k
    simp only [Classical.not_forall,Nat.not_le] at k
    obtain ⟨i,r,h⟩:=k
    have p : 0<i := by
      by_cases s : i=0
      · simp [s,peso] at h
      omega
    obtain ⟨n,t⟩:=Nat.exists_eq_add_of_le r
    have g:=a.1
    rw [t,Nat.pow_add,IntervaloVisita.suma,Nat.pow_add, Nat.mul_assoc,
        Nat.mul_left_comm (2^j)] at g
    have c:=Nat.lt_of_le_of_lt g (Nat.mul_lt_mul_of_pos_right h
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
    have b:=Nat.lt_of_mul_lt_mul_left c
    rw [t,sumar] at e
    exact ih n (by omega) e ⟨Nat.le_of_lt b,fun m=>(Nat.ne_of_lt b m).elim⟩

theorem limitar {j w Z x d y h : Nat} (r : 0<Z)
    (b : banda h Z (iterar d y)) (p : precio j (w+h) d (peso d y) x y) :
    0<y ∧ 3^w*y<2^j*(Z+1) := by
  have a:=MinimoCima.encima b
  constructor
  · apply Nat.pos_of_ne_zero
    intro f
    rw [f,BandasLibres.cero] at a
    omega
  have c:=Nat.lt_of_le_of_lt (GiroMinimo.piso d y)
    (Nat.mul_lt_mul_of_pos_left (show iterar d y<3^h*(Z+1) by omega)
      (Nat.pow_pos (by decide : 0<2)))
  have s:=Nat.mul_le_mul_right (Z+1) p.1
  rw [Nat.pow_add,Nat.mul_assoc (2^d),Nat.mul_assoc (3^w),Nat.mul_assoc (2^j),Nat.mul_left_comm (2^j)] at s
  have t:=Nat.mul_lt_mul_of_pos_right c (Nat.pow_pos (n:=w) (by decide : 0<3))
  rw [Nat.mul_assoc (3^peso d y),Nat.mul_right_comm (2^d),Nat.mul_assoc (2^d),
      Nat.mul_comm y] at t
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le t s)

theorem prefijo {n y D : Nat} (a : alta n y) (p : D≤n) : alta D y :=
  fun i h=>a i (Nat.le_trans h p)

theorem todas {D B j w Z x u : Nat} (r : 0<Z)
    (p : 2^j*(Z+1)≤3^w*(B+1)) (g : agotada D B) (k : D≤w+u+1)
    (s : BandasLibres.libre j w u x Z) :
    ∀ b, BandasLibres.libre j w b x Z := by
  rintro b h V a ⟨d,y,e,_,l⟩
  obtain ⟨n,z,v,r',t⟩:=acortar e l
  rw [←r'] at a
  obtain ⟨hz,hb⟩:=limitar r a t
  have q:=Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hb p)
  have m : n<D := Nat.lt_of_not_ge fun u=>g z hz (by omega) (prefijo v u)
  have f:=UltimoImpar.tope n z
  exact s h _ a ⟨n,z,rfl,by omega,t⟩

theorem ampliar {X D i p : Nat} (a : margen D X) (h : i≤D)
    (b : 3^p<2^i) {x : Nat} (g : X≤x) : 3^p*(x+i)<2^i*x := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le g
  rw [Nat.add_right_comm X,Nat.mul_add,Nat.mul_add (2^i)]
  exact Nat.add_lt_add_of_lt_of_le (a i h p b) (Nat.mul_le_mul_right _ (Nat.le_of_lt b))

theorem bajar {D X x n : Nat} (a : margen D X) (g : X≤x) (r : n≤D)
    (b : ¬alta n x) : ∃ i≤n, iterar i x<x := by
  induction n with
  | zero =>
    exact False.elim (b (fun i h=>by rw [show i=0 by omega]; exact Nat.le_refl _))
  | succ n ih =>
    by_cases t : alta n x
    · have h : 3^peso (n+1) x < 2^(n+1) := by
        apply Nat.lt_of_not_ge
        intro v
        apply b
        intro i s
        by_cases l : i≤n
        · exact t i l
        rw [show i=n+1 by omega]
        exact v
      exact ⟨n+1,Nat.le_refl _,Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt
        (PrecioNatural.cota (n:=n+1) (fun i l=>t i (by omega))) (ampliar a r h g))⟩
    obtain ⟨i,h,v⟩:=ih (by omega) t
    exact ⟨i,by omega,v⟩

theorem alcanza {D X x y : Nat} (a : margen D X) (g : X≤x) (l : y<x)
    (r : ∀ i≤D, 0<i → x≤iterar i y) : alta D y := by
  intro i h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    apply Nat.le_of_not_gt
    intro f
    have b : 0<i := by
      by_cases t : i=0
      · simp [t,peso] at f
      omega
    have p:=PrecioNatural.cota (n:=i) (x:=y) (fun k e=>ih k e (by omega))
    have u:=Nat.le_trans (Nat.mul_le_mul_left (2^i) (r i h b)) p
    have v:=Nat.le_trans u (Nat.mul_le_mul_left (3^peso i y) (show y+i≤x+i by omega))
    exact Nat.not_lt_of_ge v (ampliar a h f g)

theorem buscar {D X B x j : Nat} (a : margen D X) (g : X≤x) (b : x≤B)
    (u : agotada D B) (h : CimaCiclo.visita x j) :
    ∃ y d, 0<y ∧ y<x ∧ iterar d y=iterar j x ∧ d<D ∧ peso d y<D := by
  obtain ⟨y,d,p,q,e⟩:=h
  obtain ⟨n,_,t,l,r⟩:=IntervaloVisita.elegir
    (show IntervaloVisita.llega x (iterar j x) (peso d y) d y from ⟨p,q,e,Nat.le_refl _⟩)
  have z:=IntervaloVisita.altura l r
  obtain ⟨f,k,v,_⟩:=l
  have c : n<D := by
    apply Nat.lt_of_not_ge
    intro m
    exact u t f (by omega) (alcanza a g k (fun i h=>z i (Nat.le_trans h m)))
  exact ⟨t,n,f,k,v,c,Nat.lt_of_le_of_lt (UltimoImpar.tope n t) c⟩

#print axioms acortar
#print axioms todas
#print axioms bajar
#print axioms alcanza
#print axioms buscar
end UltimaAltura
