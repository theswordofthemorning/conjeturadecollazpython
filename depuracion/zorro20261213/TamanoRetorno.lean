/- Los dos relojes de la búsqueda admiten cotas independientes del índice
   en términos de razones. Incluye las bajadas que producen múltiplos de tres. -/
import RetornoVentanas
import InduccionTresClases
namespace TamanoRetorno
open Salidas RaicesGrafo VecinasPrefijo HuellaPrefijo InversaHuellas
open InduccionTresClases RetornoVentanas

theorem vecino {a : Nat} (g : 0<a) :
    ∃ l b, 9*l+2≤3*a+2 ∧ Desde a b ∧ Desde (9*l+2) b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : a%3≠0
    · obtain ⟨b,r,t,c⟩ := anterior h
      exact ⟨b/9,b,by omega,r,by rw [show 9*(b/9)+2=b by omega]; exact base _⟩
    by_cases p : a%2=0
    · obtain ⟨l,b,t,c,r⟩ := ih (a/2) (by omega) (by omega)
      exact ⟨l,b,by omega,bajar (Or.inl ⟨p,rfl⟩) c,r⟩
    obtain ⟨F,w,d⟩ := existe a
    by_cases v : F%4=1
    · obtain ⟨b,r,t,c⟩ := anterior (z:=a/2) (by omega)
      have u : Baja a (a/2) := Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,F,w,v⟩))
      exact ⟨b/9,b,by omega,bajar u r,by rw [show 9*(b/9)+2=b by omega]; exact base _⟩
    have u : FinImpar (3*a+2) (3*F) := by
      obtain ⟨r,n,f,o,e⟩ := w
      refine ⟨r,3*n,?_,by omega,?_⟩
      · rw [Nat.mul_left_comm,← f]
        omega
      rw [e,Nat.mul_left_comm]
    have s : Baja (3*a+2) (T a) :=
      Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by unfold T; split <;> omega,3*F,u,by omega⟩))
    refine ⟨a/3,T a,by omega,⟨0,a,.fin _,Or.inr (Or.inl ⟨by omega,rfl⟩)⟩,?_⟩
    rw [show 9*(a/3)+2=3*a+2 by omega]
    exact bajar s (base _)

theorem prefijar {a b c n : Nat} (p : Camino a n b) (q : Desde b c) : Desde a c := by
  induction p with
  | fin => exact q
  | paso h _ ih => exact bajar h (ih q)

theorem piso {k H x b : Nat} (g : 0<x) (q : Huella H x b)
    (s : ∀ l c, l<k → Huella H x c → ¬Desde (9*l+2) c) : 3*k≤b := by
  obtain ⟨i,t,n,a,p,d⟩ := q
  have v : 0<iterar i x := by
    suffices u : ∀ a j, 0<a → 0<iterar j a from u _ _ g
    intro a j
    induction j generalizing a with
    | zero => exact fun h => h
    | succ j ih =>
      intro h
      exact ih (T a) (by unfold T; split <;> omega)
  obtain ⟨l,c,h,r,u⟩ := vecino (cota v p).1
  have e : k≤l := Nat.le_of_not_lt fun z => s l c z ⟨i,t,prefijar p r⟩ u
  unfold Ultima T at d
  split at d <;> omega

theorem semillas {k H x b a : Nat} (g : 0<x) (q : Huella H x b)
    (s : ∀ l c, l<k → Huella H x c → ¬Desde (9*l+2) c) (p : Inicio b a) :
    3*k≤2*a+1 := by
  have := piso g q s
  unfold Inicio at p
  omega

theorem pares (m j : Nat) : iterar j (2^j*m)=m := by
  induction j with
  | zero => simp [iterar]
  | succ j ih =>
    rw [iterar,Nat.pow_succ',Nat.mul_assoc,paso (2^j*m) (Or.inl rfl),ih]

theorem corto {m k : Nat} (c : m%3≠0) (g : 32*m<9*k+2) :
    ∃ l j, l<k ∧ j≤5 ∧ iterar j (9*l+2)=m := by
  have p : ∃ j, j≤5 ∧ (2^j*m)%9=2 := by
    have e : m%9=1 ∨ m%9=2 ∨ m%9=4 ∨ m%9=5 ∨ m%9=7 ∨ m%9=8 := by omega
    rcases e with q|q|q|q|q|q
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨5,by decide,by omega⟩
    · exact ⟨2,by decide,by omega⟩
    · exact ⟨3,by decide,by omega⟩
    exact ⟨4,by decide,by omega⟩
  obtain ⟨j,t,r⟩ := p
  have z := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0<2) t)
  refine ⟨(2^j*m)/9,j,by omega,t,?_⟩
  rw [show 9*((2^j*m)/9)+2=2^j*m by omega]
  exact pares m j


def Contacto (k H J x : Nat) :=
    ∃ l a b, l<k ∧ Lado l a ∧ Huella H x b ∧ Huella J a b

def Local (H J L x m i : Nat) :=
    ∃ n s b, n≤L ∧ Huella H x b ∧ Inicio b s ∧ (∀ t, t≤i → m≤iterar t m) ∧
      Camino (iterar i m) n s ∧ (m<J ∨ VentanasHuella.Ventana m J n s)

theorem inmediato {k H J x b : Nat} (g : 0<x) (p : Huella H x b) (l : b<3*k) :
    Contacto k H J x := by
  apply Classical.byContradiction
  intro f
  have h : ∀ l c, l<k → Huella H x c → ¬Desde (9*l+2) c := by
    intro t b u v w
    exact f ⟨t,9*t+2,b,u,Or.inl rfl,v,0,Nat.zero_le _,w⟩
  exact Nat.not_lt_of_le (piso g p h) l

theorem cerrar {k H J L x m i : Nat} (v : Local H J L x m i)
    {l a j : Nat} (g : l<k) (p : Lado l a) (d : j+i≤J) (u : iterar j a=m) :
    Contacto k H J x := by
  obtain ⟨n,s,b,_,h,y,_,w,_⟩ := v
  refine ⟨l,a,b,g,p,h,j+i,d,?_⟩
  rw [sumar,u]
  exact ⟨n,s,w,ultimo.mpr y⟩

theorem cinco {k H J L x m i : Nat} (v : Local H J L x m i)
    (c : m%3≠0) (g : 32*m<9*k+2) (u : i+5≤J) : Contacto k H J x := by
  obtain ⟨l,j,w,t,d⟩ := corto c g
  exact cerrar v w (Or.inl rfl) (by omega) d

open VentanasHuella in
theorem exacto {k H J L x : Nat}
    (longitud : ∀ b s, Huella H x b → Inicio b s →
      3^(L+1)*(3^J*(81*k-61+1))<4^(L+1)*(2^J*(s-1))) :
    Contacto k H J x ↔ ∃ m i, m%3≠0 ∧ m≤81*k-61 ∧ i≤J ∧ Local H J L x m i ∧
      ∃ l a j p, l<k ∧ Lado l a ∧ j+i≤J ∧ Banda m j p a ∧ iterar j a=m := by
  constructor
  · rintro ⟨l,a,b,g,p,h,o,z,n,s,w,u⟩
    have r := ultimo.mp u
    obtain ⟨j,v,t⟩ := elegir a o
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le v
    rw [sumar] at w
    have d := permitido p j
    have y : iterar j a≤81*k-61 := Nat.le_trans (t 0 (by omega))
      (by change a≤_; unfold Lado at p; omega)
    have q : ∀ r, r≤i → iterar j a≤iterar r (iterar j a) := by
      intro r f
      rw [← sumar]
      exact t _ (by omega)
    have c : n≤L := by
      have a' := alto (H:=J) (by omega : i≤J) (by omega) w
      apply Nat.le_of_not_lt
      intro e
      have := acortar a' (by omega : L+1≤n)
      have := Nat.mul_le_mul_left (3^(L+1)) (Nat.mul_le_mul_left (3^J)
        (by omega : iterar j a+1≤81*k-61+1))
      have := longitud b s h r
      omega
    refine ⟨iterar j a,i,d,y,by omega,⟨n,s,b,c,h,r,q,w,?_⟩,
      l,a,j,TresUnos.peso j a,g,p,z,⟨t 0 (by omega),retorno (by omega) rfl
        (fun _ e => t _ (by omega))⟩,rfl⟩
    by_cases e : iterar j a<J
    · exact Or.inl e
    exact Or.inr (ventana (by omega) (by omega) q w)
  rintro ⟨m,i,_,_,_,u,l,a,j,_,g,p,t,_,d⟩
  exact cerrar u g p t d

#print axioms vecino
#print axioms piso
#print axioms semillas
#print axioms corto
#print axioms inmediato
#print axioms cerrar
#print axioms cinco
#print axioms exacto
end TamanoRetorno
