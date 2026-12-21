import IntervaloVisita

/- Cota del número de impares hasta la primera llegada del mapa
   (3u−1)/2 a 1 en función del número de pares. -/
namespace UltimoImpar
open Salidas Reinicios

theorem sexto (a b : Nat) (e : a+1=b) (i : Nat) :
    b^(i+1) ≤ a^(i+1)+(i+1)*b^i := by
  induction i with
  | zero => simp [e]
  | succ i ih =>
    have w : a^(i+1)≤b^(i+1) := Nat.pow_le_pow_left (by omega) _
    have g:=Nat.mul_le_mul_right b ih
    rw [Nat.add_mul,Nat.mul_assoc,←Nat.pow_succ,←Nat.pow_succ] at g
    refine Nat.le_trans g ?_
    have l : a^(i+1)*b=a^(i+1+1)+a^(i+1) := by
      rw [←e,Nat.mul_add, Nat.mul_one, Nat.pow_succ a (i+1)]
    simp only [Nat.succ_eq_add_one] at *
    rw [l, Nat.add_mul (i+1) 1, Nat.one_mul]
    omega

theorem bajo (u : Nat) (h : 3≤u) :
    (u-2)*(3*u)^6 ≤ u*(3*u-1)^6 := by
  have e:=sexto (3*u-1) (3*u) (by omega) 5
  have t:=Nat.mul_le_mul_left u e
  have r : u*(6*(3*u)^5)=2*(3*u)^6 := by
    rw [show 6=2*3 by decide,Nat.pow_succ (3*u) 5]
    ac_rfl
  rw [show 5+1=6 by decide,Nat.mul_add u,r] at t
  rw [Nat.mul_sub_right_distrib]
  omega

def prod (a : List Nat) (c : Nat) := (a.map (fun u => 3*u-c)).prod

theorem sacar {a : List Nat} {u : Nat} (c : Nat) (hu : u∈a) :
    prod a c = (3*u-c)*prod (a.erase u) c := by
  induction a with
  | nil => simp at hu
  | cons x a ih =>
    by_cases e : x=u
    · subst x
      simp [prod]
    have f:=ih ((List.mem_cons.mp hu).resolve_left (Ne.symm e))
    simp only [prod] at f
    simp [prod,e,f,Nat.mul_left_comm]

def apto (a : List Nat) := ∀ u∈a, 3≤u ∧ u%2=1

theorem grande {a : List Nat} {p : Nat} (ha : a.Nodup) (hp : a.length=p+1)
    (h : apto a) : ∃ u∈a, 2*p+3≤u := by
  apply Classical.byContradiction
  intro b
  have d : ∀ u∈a, (u/2-1)∈List.range p := by
    intro u hu
    have e : ¬2*p+3≤u := fun e=>b ⟨u,hu,e⟩
    obtain ⟨_,_⟩:=h u hu
    rw [List.mem_range]
    omega
  have t:=FranjaPalabras.inyectar a _ _ ha d (by
    intro x hx v hv g
    have r:=h x hx
    have s:=h v hv
    omega)
  rw [List.length_range] at t
  omega

theorem paso {p u : Nat} (h : 2*p+3≤u) :
    (2*p+1)*(3*u)^6 ≤ (2*p+3)*(3*u-1)^6 := by
  have b:=bajo u (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<u)
  rw [←Nat.mul_assoc,Nat.mul_left_comm u (2*p+3)]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ b)
  rw [←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_sub_left_distrib,
      Nat.add_mul, Nat.mul_comm u]
  have a:=Nat.mul_le_mul_right 2 h
  omega

theorem telescopio {a : List Nat} (ha : a.Nodup) (h : apto a) :
    (prod a 0)^6 ≤ (2*a.length+1)*(prod a 1)^6 := by
  suffices v : ∀ p (b : List Nat), b.Nodup → b.length=p → apto b →
      (prod b 0)^6 ≤ (2*p+1)*(prod b 1)^6 from v _ _ ha rfl h
  intro p
  induction p with
  | zero =>
    intro b _ e _
    simp [List.length_eq_zero_iff.mp e,prod]
  | succ p ih =>
    intro b hb e l
    obtain ⟨u,hu,r⟩:=grande hb e l
    have s:=ih (b.erase u) (List.Nodup.erase _ hb)
      (by rw [List.length_erase_of_mem hu,e,Nat.add_sub_cancel])
      (fun v hv=>l v (List.mem_of_mem_erase hv))
    rw [sacar 1 hu,sacar 0 hu,Nat.sub_zero,Nat.mul_pow (3*u),Nat.mul_pow (3*u-1),
        show 2*(p+1)+1=2*p+3 by omega]
    refine Nat.le_trans (Nat.mul_le_mul_left _ s) ?_
    rw [←Nat.mul_assoc,Nat.mul_comm _ (2*p+1),←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (paso r)

def F (u : Nat) := if u%2=0 then u/2 else (3*u-1)/2

def seguir : Nat → Nat → Nat
  | 0,u => u
  | n+1,u => seguir n (F u)

def imp : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,u => if u%2=0 then imp n (F u) else u::imp n (F u)

theorem sumarF (i j u : Nat) : seguir (i+j) u = seguir j (seguir i u) := by
  induction i generalizing u with
  | zero => simp [seguir]
  | succ i ih => rw [Nat.succ_add,seguir,ih,seguir]

theorem fijo (n : Nat) : seguir n 1=1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem presente {n u x : Nat} (h : x∈imp n u) :
    x%2=1 ∧ ∃ i<n, seguir i u=x := by
  induction n generalizing u with
  | zero => simp [imp] at h
  | succ n ih =>
    rw [imp] at h
    have w : (x=u ∧ u%2=1) ∨ x∈imp n (F u) := by
      split at h
      · exact Or.inr h
      rcases List.mem_cons.mp h with e|e
      · exact Or.inl ⟨e,by omega⟩
      exact Or.inr e
    rcases w with ⟨rfl,e⟩|q
    · exact ⟨e,0,Nat.zero_lt_succ _,rfl⟩
    obtain ⟨e,i,hi,d⟩:=ih q
    exact ⟨e,i+1,by omega,d⟩

def primera (n u : Nat) := seguir n u=1 ∧ ∀ i<n, 1<seguir i u

theorem ruta {n u : Nat} (h : primera n u) : (imp n u).Nodup ∧ apto (imp n u) := by
  refine ⟨?_,?_⟩
  · induction n generalizing u with
    | zero => simp [imp]
    | succ n ih =>
      have g : primera n (F u) := ⟨h.1,fun i hi=>h.2 (i+1) (by omega)⟩
      rw [imp]
      split
      · exact ih g
      refine List.nodup_cons.mpr ⟨fun e => ?_,ih g⟩
      obtain ⟨_,i,hi,a⟩:=presente e
      have b:=h.1
      rw [show n+1=(i+1)+(n-i) by omega,sumarF,show seguir (i+1) u=u from a] at b
      have r:=h.2 (n-i) (by omega)
      omega
  intro x hx
  obtain ⟨e,i,hi,rfl⟩:=presente hx
  have r:=h.2 i hi
  omega

theorem producto (n u : Nat) :
    2^n*seguir n u*prod (imp n u) 0 =
    3^(imp n u).length*u*prod (imp n u) 1 := by
  induction n generalizing u with
  | zero => simp [seguir,imp,prod]
  | succ n ih =>
    have e:=ih (F u)
    rw [Nat.pow_succ',seguir,imp]
    split
    next h =>
      have a : 2*F u=u := by simp [F,h]; omega
      rw [Nat.mul_assoc 2,Nat.mul_assoc 2,e]
      conv => rhs; arg 1; arg 2; rw [←a]
      ac_rfl
    next h =>
      have a : 2*F u=3*u-1 := by simp [F,h]; omega
      rw [List.length_cons,Nat.pow_succ]
      change _ * ((3*u-0)*prod _ 0) = _ * ((3*u-1)*prod _ 1)
      rw [Nat.sub_zero]
      refine Eq.trans (b:=2*(2^n*seguir n (F u)*prod (imp n (F u)) 0)*(3*u)) (by ac_rfl) ?_
      rw [e,←a]
      ac_rfl

theorem factor {a : List Nat} (h : apto a) : 0<prod a 1 := by
  induction a with
  | nil => simp [prod]
  | cons x a ih =>
    have e:=h x (by simp)
    change 0<(3*x-1)*prod a 1
    exact Nat.mul_pos (by omega) (ih (fun u hu=>h u (by simp [hu])))

theorem precio {n u : Nat} (h : primera n u) :
    3^(6*(imp n u).length)*u^6 ≤ 2^(6*n)*(2*(imp n u).length+1) := by
  obtain ⟨d,e⟩:=ruta h
  have a:=telescopio d e
  have p:=producto n u
  rw [h.1,Nat.mul_one] at p
  rw [Nat.mul_comm 6 (imp n u).length, Nat.mul_comm 6 n,
      Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (factor e) (n:=6))
  rw [←Nat.mul_pow,←p,Nat.mul_pow (2^n),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ a

theorem mismo (n : Nat) {y u v : Nat} (h : y+u=2^n*v) :
    (imp n u).length=peso n y ∧ iterar n y+seguir n u=3^peso n y*v ∧
    ∀ i<n, iterar i y%2=seguir i u%2 := by
  induction n generalizing y u v with
  | zero => simpa [imp,iterar,peso,seguir] using h
  | succ n ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at h
    have b : y%2=u%2 := by omega
    have e : T y+F u=2^n*(3^(y%2)*v) := by
      rw [Nat.mul_left_comm]
      rcases Nat.mod_two_eq_zero_or_one y with p|p <;> rw [p] <;>
        unfold T F <;> split <;> split <;> simp <;> omega
    obtain ⟨r,t,s⟩:=ih e
    rw [imp,peso,iterar,seguir,Nat.pow_add,Nat.mul_comm (3^(y%2)),Nat.mul_assoc]
    refine ⟨?_,t,?_⟩
    · split
      · omega
      rw [List.length_cons]; omega
    intro i hi
    cases i with
    | zero => exact b
    | succ i => exact s _ (by omega)

theorem tope (n x : Nat) : peso n x ≤ n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [peso]
    have :=ih (T x)
    omega

theorem refleja {n y v : Nat} (r : iterar (n+1) y+1=3^(n+1)*v)
    (e : iterar n y%2=0) :
    ∃ u, primera (n+1) u ∧ (imp (n+1) u).length=peso (n+1) y := by
  let p:=peso (n+1) y
  let t:=3^(n+1-p)*v
  have g : 3^(n+1)*v=3^p*t := by
    unfold t
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (tope _ _)]
  rw [g] at r
  have a : y<2^(n+1)*t := by
    have d:=Nat.mul_lt_mul_of_pos_left (show iterar (n+1) y<3^p*t by omega)
      (Nat.pow_pos (n:=n+1) (by decide : 0<2))
    rw [Nat.mul_left_comm] at d
    apply Nat.lt_of_mul_lt_mul_left (a:=3^p)
    exact Nat.lt_of_le_of_lt (GiroMinimo.piso _ _) d
  let u:=2^(n+1)*t-y
  have h : y+u=2^(n+1)*t := Nat.add_sub_of_le (Nat.le_of_lt a)
  obtain ⟨k,l,c⟩:=mismo _ h
  change iterar (n+1) y+seguir (n+1) u=3^p*t at l
  refine ⟨u,⟨by omega,?_⟩,k⟩
  intro i hi
  have pos : 0<seguir i u := by
    have positivo : ∀ j m, 0<m → 0<seguir j m := by
      intro j
      induction j with
      | zero => exact fun _ g=>g
      | succ j ih =>
        intro m b
        rw [seguir]
        apply ih
        unfold F
        split <;> omega
    exact positivo _ _ (by unfold u; omega)
  apply Nat.lt_of_not_ge
  intro z
  have f : seguir n u=1 := by
    have t:=sumarF i (n-i) u
    rw [Nat.add_sub_of_le (by omega : i≤n),show seguir i u=1 by omega,fijo] at t
    exact t
  have eq:=c n (by omega)
  omega

def supera (q s : Nat) := 2^(6*(q+s))*(2*q+1) < 3^(6*q)*64

theorem persiste {q s : Nat} (h : supera q s) : supera (q+1) s := by
  unfold supera at *
  have e : 64*(2*(q+1)+1) ≤ 729*(2*q+1) := by omega
  rw [show 6*(q+1+s)=6+6*(q+s) by omega,show 6*(q+1)=6+6*q by omega,
      Nat.pow_add,Nat.pow_add,Nat.mul_assoc 729]
  have t:=Nat.mul_lt_mul_of_pos_left h (by decide : 0<729)
  refine Nat.lt_of_le_of_lt ?_ t
  rw [Nat.mul_assoc,Nat.mul_left_comm 64,Nat.mul_left_comm 729]
  exact Nat.mul_le_mul_left _ e

theorem largo {q s n u : Nat} (g : supera q s) (h : primera (n+1) u)
    (c : n+1≤(imp (n+1) u).length+s) : n+1<q+s := by
  let p:=(imp (n+1) u).length
  change n+1≤p+s at c
  suffices t : p<q by omega
  apply Nat.lt_of_not_ge
  intro a
  have r : supera p s := by
    have b : ∀ d, supera (q+d) s := by
      intro d
      induction d with
      | zero => exact g
      | succ d ih => exact persiste ih
    simpa [Nat.add_sub_of_le a] using b (p-q)
  have f : 2≤u:=h.2 0 (by omega)
  have z:=Nat.le_trans
    (Nat.mul_le_mul_left (3^(6*p)) (Nat.pow_le_pow_left f 6)) (precio h)
  have e:=Nat.le_trans z (Nat.mul_le_mul_right (2*p+1)
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left 6 c)))
  exact Nat.not_lt_of_ge e r

theorem ultimo_par {q s n y v : Nat} (g : supera q s)
    (c : n+1≤peso (n+1) y+s) (r : iterar (n+1) y+1=3^(n+1)*v)
    (e : iterar n y%2=0) : n+1<q+s := by
  obtain ⟨u,h,l⟩:=refleja r e
  exact largo g h (by rw [l]; exact c)

theorem numero : supera 263 153 ∧ supera 261 152 ∧ supera 248 144 := by
  unfold supera
  decide +kernel

#print axioms precio
#print axioms refleja
#print axioms ultimo_par
#print axioms numero
end UltimoImpar
