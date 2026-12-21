import FranjaPalabras

/- Se permite una unión de ciclos y de tramos. Sólo se pide inyectividad
   en las flechas que se conservan dentro de la lista. -/
namespace FranjaVisitas
open Salidas FranjaPalabras

def cantidad (a : List Nat) (p : Nat → Bool) := (a.filter p).length

theorem dos (a : List Nat) (p q r : Nat → Bool)
    (e : ∀ x∈a, p x → q x = true ∨ r x = true) :
    cantidad a p ≤ cantidad a q + cantidad a r := by
  unfold cantidad
  induction a with
  | nil => simp
  | cons x a ih =>
    have h:=ih (fun y hy => e y (by simp [hy]))
    have f:=e x (by simp)
    simp only [List.filter_cons]
    split <;> split <;> split <;> grind

theorem partir (a : List Nat) (f : Nat → Bool) :
    (a.filter f).length+(a.filter (fun x => !f x)).length = a.length := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases h : f x <;> simp [h] <;> omega

structure Red (h : Nat) where
  sitios : List Nat
  activa : Nat → Bool
  distintos : sitios.Nodup
  rango : ∀ x∈sitios, 0<x ∧ x<2^h
  dentro : ∀ x∈sitios, activa x → T x ∈ sitios
  unico : ∀ x∈sitios, activa x → ∀ y∈sitios, activa y → T x=T y → x=y

variable {h : Nat} (r : Red h)

def V (j : Nat) := cantidad r.sitios (fun x => x<2^j)
def cortes := cantidad r.sitios (fun x => !r.activa x)

def falla (L M : Nat) : Nat → Nat → Bool
  | 0,x => x<2^M
  | n+1,x => x<2^L || !r.activa x || falla L M n (T x)

theorem descartes (L M n : Nat) :
    cantidad r.sitios (falla r L M n) ≤ n*(V r L+cortes r) + V r M := by
  induction n with
  | zero => simp [V,cantidad,falla]
  | succ n ih =>
    let f := fun x => decide (x<2^L) || !r.activa x
    let g := fun x => r.activa x && falla r L M n (T x)
    have a : cantidad r.sitios (falla r L M (n+1)) ≤
        cantidad r.sitios f+cantidad r.sitios g := by
      apply dos
      intro x _ q
      cases u : r.activa x <;> simp [g,f,falla,u] at q ⊢ <;> grind
    have b : cantidad r.sitios f ≤ V r L+cortes r := by
      unfold V cortes
      exact dos _ _ _ _ (fun x _ c => by simpa [f] using c)
    have c : cantidad r.sitios g ≤ cantidad r.sitios (falla r L M n) := by
      unfold cantidad
      apply inyectar _ _ T (r.distintos.sublist List.filter_sublist)
      · intro x hx
        simp [g] at hx
        exact List.mem_filter.mpr ⟨r.dentro _ hx.1 hx.2.1,hx.2.2⟩
      intro x hx y hy e
      simp [g] at hx hy
      exact r.unico x hx.1 hx.2.1 y hy.1 hy.2.1 e
    rw [Nat.succ_mul]
    omega

theorem queda {L M n x : Nat} (hm : L≤M)
    (q : x∈r.sitios) (g : falla r L M n x=false) :
    (∀ i≤n, 2^L≤iterar i x ∧ iterar i x<2^h) ∧ 2^M≤iterar n x := by
  induction n generalizing x with
  | zero =>
    have b:=(r.rango x q).2
    have c:=Nat.pow_le_pow_right (by decide : 0<2) hm
    simp [falla] at g
    simp [iterar]
    omega
  | succ n ih =>
    simp [falla] at g
    obtain ⟨a,b⟩:=ih (r.dentro x q g.1.2) g.2
    refine ⟨?_,b⟩
    intro i hi
    cases i with
    | zero => exact ⟨g.1.1,(r.rango x q).2⟩
    | succ i => exact a i (by omega)

#print axioms descartes
#print axioms queda

def capas (h H k d : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,t => grupo h H k d t + capas h H k d n (t+1)

theorem guardar {H k d n t : Nat} (a : List Nat) (ha : a.Nodup)
    (hk : k≤H) (e : t+n=k)
    (c : ∀ x∈a, x<2^(H-t) ∧ enFranja h H k d x) :
    a.length ≤ capas h H k d n t := by
  induction n generalizing t a with
  | zero =>
    cases a with
    | nil => exact Nat.zero_le _
    | cons x a =>
      obtain ⟨b,f⟩:=c x (by simp)
      have p:= (f.1 0 (by omega)).1
      rw [iterar] at p
      rw [show t=k by omega] at b
      omega
  | succ n ih =>
    let l:=H-t-1
    let alta := fun x => decide (2^l≤x)
    have y : (a.filter alta).length ≤ grupo h H k d t := by
      apply cota_grupo _ (ha.sublist List.filter_sublist) (by omega)
      intro x hx
      obtain ⟨u,v⟩:=List.mem_filter.mp hx
      exact ⟨of_decide_eq_true v,c x u⟩
    have z : (a.filter (fun x => !alta x)).length ≤ capas h H k d n (t+1) := by
      apply ih _ (ha.sublist List.filter_sublist) (by omega)
      intro x hx
      simp [alta] at hx
      exact ⟨by rw [show H-(t+1)=l by unfold l; omega]; exact hx.2,(c x hx.1).2⟩
    rw [capas,←partir a alta]
    exact Nat.add_le_add y z

theorem reducir (H k d : Nat) (hk : k≤H) (hd : d≤k) :
    V r H ≤ H*(V r (H-k)+cortes r) + V r (H-d) + capas h H k d k 0 := by
  let f:=falla r (H-k) (H-d) H
  let g:=fun x => decide (x<2^H) && !f x
  have a : V r H ≤ cantidad r.sitios f+cantidad r.sitios g := by
    unfold V
    apply dos
    intro x _ p
    cases e : f x <;> simp [g,e,p]
  refine Nat.le_trans a (Nat.add_le_add (descartes r (H-k) (H-d) H) ?_)
  apply guardar _ (r.distintos.sublist List.filter_sublist) hk (by omega)
  intro x hx
  simp [g] at hx
  exact ⟨by simpa using hx.2.1,queda r (by omega) hx.1 hx.2.2⟩

#print axioms guardar
#print axioms reducir
end FranjaVisitas
