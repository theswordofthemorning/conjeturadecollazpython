import BandasLibres
import GiroMinimo

/- Un cierre en una clase se puede llevar a cualquier fecha posterior.
   La profundidad puede depender de la clase pero es finita. -/
namespace MinimoAbierto
open Salidas Reinicios PrecioLibre FinDeRacha UnSigno

structure Nodo where
  j : Nat
  w : Nat
  x : Nat
  z : Nat

def valido (a : Nodo) := 0<a.w ∧ a.z%3≠0
def cierra (a : Nodo) (u : Nat) := cierre a.j a.w u a.x a.z

def alza (a : Nodo) (u q : Nat) : Nodo :=
  ⟨a.j, a.w, a.x+2^a.j*(3^u*q), a.z+3^(a.w+u)*q⟩

def paso (a : Nodo) : Nodo := ⟨a.j+1, a.w+a.z%2, a.x, T a.z⟩
def hijo (a : Nodo) (u e : Nat) := paso (alza a u e)
def recorre (a : Nodo) (k : Nat) : Nodo :=
  ⟨a.j+k, a.w+peso k a.z, a.x, iterar k a.z⟩

def finito (a : Nodo) (u : Nat) : Prop :=
  ∃ k, ∀ q, cierra (recorre (alza a u q) k) u

theorem unidad {z : Nat} (r : z%3≠0) : T z%3≠0 := by
  unfold T
  split <;> omega

theorem mismo {a : Nodo} (h : valido a) (u q : Nat) : valido (alza a u q) := by
  refine ⟨h.1,?_⟩
  change (a.z+3^(a.w+u)*q)%3≠0
  have := h.1
  rw [show a.w+u=a.w+u-1+1 by omega,Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left]
  exact h.2

theorem sigue {a : Nodo} (h : valido a) : valido (paso a) :=
  ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right ..), unidad h.2⟩

theorem uno (a : Nodo) (k : Nat) :
    recorre a (k+1)=recorre (paso a) k := by
  simp only [recorre,paso,peso,iterar,Nat.add_assoc,Nat.add_left_comm,
    Nat.add_comm]

theorem final (a : Nodo) (k : Nat) :
    recorre a (k+1)=paso (recorre a k) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [uno,ih,←uno]

theorem correcto {a : Nodo} (h : valido a) (k : Nat) : valido (recorre a k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [final]; exact sigue ih

theorem prolonga {a : Nodo} {k n u : Nat} (h : valido a)
    (d : cierra (recorre a k) u) (e : k≤n) : cierra (recorre a n) u := by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le e
  clear e
  induction b with
  | zero => exact d
  | succ i ih =>
    rw [←Nat.add_assoc,final]
    exact persiste ih (correcto h (k+i)).1 (correcto h (k+i)).2

theorem bifurca (a : Nodo) (u e q : Nat) :
    paso (alza a u (e+2*q)) = alza (hijo a u e) u q := by
  have p:=bit (a.z+3^(a.w+u)*e) 0 (3^(a.w+u)*q)
  simp only [Nat.pow_zero,Nat.one_mul] at p
  have r : a.z+3^(a.w+u)*(e+2*q) = a.z+3^(a.w+u)*e+2*(3^(a.w+u)*q) := by
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm (3^(a.w+u)) 2]
  simp only [hijo,paso,alza,r,p.1,p.2]
  congr 1
  · rw [Nat.pow_succ,Nat.mul_add,Nat.mul_add,←Nat.add_assoc]
    congr 1
    ac_rfl
  · rw [show a.w+(a.z+3^(a.w+u)*e)%2+u=(a.z+3^(a.w+u)*e)%2+(a.w+u)
          by omega,Nat.pow_add 3 ((a.z+_)%2),Nat.mul_assoc]

theorem inmediato {a : Nodo} {u : Nat} (h : valido a) (d : cierra a u) : finito a u :=
  ⟨0,fun q => (familia h.1 q).mpr d⟩

theorem hereda {a : Nodo} {u : Nat} (h : valido a) (d : finito a u)
    (e : Nat) : finito (hijo a u e) u := by
  obtain ⟨k, hk⟩ := d
  refine ⟨k,fun q=>?_⟩
  rw [←bifurca,←uno]
  exact prolonga (mismo h _ _) (hk _) (by omega)

theorem divide {a : Nodo} {u : Nat} (h : valido a) :
    finito a u ↔ finito (hijo a u 0) u ∧ finito (hijo a u 1) u := by
  refine ⟨fun d=>⟨hereda h d 0,hereda h d 1⟩,?_⟩
  rintro ⟨⟨k,hk⟩,⟨n,hn⟩⟩
  refine ⟨max k n+1,fun q=>?_⟩
  rw [uno]
  rcases Nat.mod_two_eq_zero_or_one q with e|e
  · rw [show q=0+2*(q/2) by omega,bifurca]
    exact prolonga (mismo (sigue (mismo h _ _)) _ _) (hk _) (by omega)
  rw [show q=1+2*(q/2) by omega,bifurca]
  exact prolonga (mismo (sigue (mismo h _ _)) _ _) (hn _) (by omega)


theorem racha (z k : Nat) (h : 2^k ∣ z+1) : peso k z=k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t,ht⟩:=h
    rw [Nat.pow_succ',Nat.mul_assoc] at ht
    have p : z%2=1 := by omega
    have g : T z+1=2^k*(3*t) := by
      rw [T,ite_eq_right (by omega : z%2≠0),Nat.mul_left_comm (2^k) 3]
      omega
    rw [peso,p,ih _ ⟨_,g⟩]
    omega

theorem cola (z k p : Nat) : ∃ q, peso k (z+3^p*q)=k := by
  have h : (z+1)%2^k < 2^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  obtain ⟨q,_,e⟩:=GiroMinimo.resuelve k p (2^k-(z+1)%2^k)
  refine ⟨q,racha _ _ (Nat.dvd_of_mod_eq_zero ?_)⟩
  rw [Nat.add_right_comm z, Nat.add_mod,e,Nat.add_mod_mod]
  rw [Nat.add_sub_of_le (Nat.le_of_lt h), Nat.mod_self]

theorem abierto {a : Nodo} {u : Nat} (h : valido a)
    (b : 2^a.j<3^a.w) (s : BandasLibres.libre a.j a.w u a.x a.z) :
    ¬finito a u := by
  rintro ⟨k,hk⟩
  obtain ⟨q,e⟩:=cola a.z k (a.w+u)
  have r : peso k (alza a u q).z=k := e
  have t:=BandasLibres.unos (BandasLibres.traslada s q) b e
  have d:=hk q
  have v:=(correcto (mismo h u q) k).2
  unfold cierra recorre at d
  simp only [r] at d
  exact BandasLibres.no_cierre t v d

#print axioms inmediato
#print axioms divide
#print axioms abierto


/- Un rechazo de la criba implica un pase directo. -/
open GiroMinimo
def pisos (J : Nat) := ∀ j, 16≤j → j≤J → 3^(4961*j/7863)<2^j
def tabla (i : Nat) := decide (3^(4961*i/7863)<2^i)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem hasta688 : pisos 688 := by
  have h : (List.range 689).all (fun i => decide (i<16) || tabla i)=true := by decide +kernel
  intro j l r
  have g:=List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  simpa [tabla, Nat.not_lt_of_ge l] using g

theorem directo {v j u x z : Nat} (h : 3^v<2^j) : pase j v u x z := by
  refine ⟨0,z,rfl,Nat.zero_le _,?_⟩
  simp only [precio,peso,Nat.pow_zero,Nat.one_mul,Nat.mul_one]
  omega

theorem marca {z : Nat} (h : z%3≠0) :
    ((z%2==0) && !(z%3==1)) = (T z%3==1) := by
  apply Bool.eq_iff_iff.mpr
  simp [T]
  split <;> omega

theorem falla {j w x z k u : Nat} {p : Bool} (l : 16≤j) (r : j+k≤688)
    (a : 0<w) (b : z%3≠0) (m : p=true → pase j (w-1) u x (izquierda z))
    (h : criba k j w (z%3==1) p z=false) :
    pase (j+k) (w+peso k z) u x (iterar k z) := by
  induction k generalizing j w z p with
  | zero => contradiction
  | succ k ih =>
    have aux : (p || decide (w≤4961*j/7863+1))=true →
        pase j (w-1) u x (izquierda z) := by
      intro g
      rcases Bool.or_eq_true_iff.mp g with e|e
      · exact m e
      have := of_decide_eq_true e
      exact directo (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega))
        (hasta688 j l (by omega)))
    rw [criba] at h
    simp only [Bool.and_eq_false_iff,Bool.not_eq_false',Bool.and_eq_true,beq_iff_eq,
      Bool.or_eq_true,decide_eq_true_eq] at h
    rw [show j+k.succ=j+1+k by omega,peso,←Nat.add_assoc,iterar]
    rcases h with ⟨t,g⟩|f
    · apply PrecioLibre.sigue
      rcases g with c|⟨e,g⟩
      · rw [t,Nat.add_zero]
        exact directo (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega))
          (hasta688 (j+1) (by omega) (by omega)))
      have q:=avanza (aux (by simpa using g))
      have eq:=desde_uno z e
      simp only [auxiliar,t,ite_true] at eq
      rw [eq,show w-1+izquierda z%2=w+z%2 by unfold izquierda; omega] at q
      exact q
    rw [marca b] at f
    refine ih (by omega) (by omega) (by omega) (unidad b) ?_ f
    intro e
    have v:=Bool.and_eq_true_iff.mp e
    have c:=v.1
    simp at c
    obtain ⟨s,_,t,_⟩:=desde_dos z (by omega)
    have q:=avanza (aux v.2)
    rw [s,t,show w-1+z%2=w+z%2-1 by omega] at q
    exact q

#print axioms hasta688
#print axioms falla


theorem permiso {j v u k x z : Nat} (l : u≤k) (h : pase j v u x z) :
    pase j v k x z := by
  obtain ⟨d,y,e,r,g⟩:=h
  exact ⟨d,y,e,by omega,g⟩

theorem afina {a : Nodo} {u v : Nat} (c : finito a u) (h : u≤v) : finito a v := by
  obtain ⟨k,hk⟩:=c
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h
  refine ⟨k,fun q=>?_⟩
  have g:=hk (3^i*q)
  rw [show alza a u (3^i*q) = alza a (u+i) q by
        simp only [alza,Nat.pow_add,Nat.mul_assoc]] at g
  rcases g with f|⟨d,e⟩
  · exact Or.inl (permiso h f)
  exact Or.inr ⟨permiso h d,permiso h e⟩

def raiz (x j : Nat) : Nodo := ⟨j,peso j x,x,iterar j x⟩

theorem sucesion (x j k : Nat) :
    raiz x (j+k)=recorre (raiz x j) k := by
  simp only [raiz,recorre,IntervaloVisita.suma,sumar]

theorem posterior {x j k u : Nat} (v : valido (raiz x j))
    (h : finito (raiz x j) u) (l : j≤k) : finito (raiz x k) u := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
  clear l
  rw [sucesion]
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [final]
    have t:=hereda (correcto v i) ih 0
    simpa [hijo,alza] using t

theorem desde {x r t j k : Nat} (u : Nat) (g : 16≤j) (l : j+k≤688)
    (a : 0<peso j r) (b : iterar j r%3≠0)
    (s : iterar j x=iterar j r+3^(peso j r+2)*t ∧ peso j x=peso j r)
    (h : criba k j (peso j r) (iterar j r%3==1) false (iterar j x)=false) :
    finito (raiz x (j+k)) u := by
  obtain ⟨i,w⟩:=s
  have e : iterar j x%3=iterar j r%3 := by
    rw [i,show peso j r+2=(peso j r+1)+1 by omega,Nat.pow_succ',Nat.mul_assoc,
        Nat.add_mul_mod_self_left]
  have v : valido (raiz x j) := by
    simp only [valido,raiz,w,e]
    exact ⟨a,b⟩
  rw [←w,←e] at h
  rw [sucesion]
  exact inmediato (correcto v k) (Or.inl (falla (p:=false) g l v.1 v.2 (by simp) h))

theorem rechazo {r t k : Nat} (u : Nat) (h : viva r k t=false) (l : 16+k≤688)
    (a : 0<peso 16 r) (b : iterar 16 r%3≠0) :
    finito (raiz (base r t) (16+k)) u :=
  desde (j:=16) (k:=k) (x:=base r t) (r:=r) (t:=t) u (by decide) l a b (entrada r t) h

#print axioms afina
#print axioms posterior
#print axioms rechazo
end MinimoAbierto
