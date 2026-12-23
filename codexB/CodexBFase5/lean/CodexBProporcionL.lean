import CodexBCertificadoLocal

/- Codex B · Recuento uniforme de los orígenes sin certificado de vuelta.
   En cada intervalo diádico se cuentan también los períodos muy largos. -/
namespace CodexBProporcionL
open Salidas Finset CodexBFila CodexBRecorrido CodexBMarcasAltura
open CodexBCertificadoLocal CodexBVecindad
variable {x y D J k N i j : ℕ} {S : Finset ℕ}

def Acotada (J x : ℕ) :=
  (∃ i, i<2^(78*J) ∧ L^[i+1] x=x) ∧
  ∀ j, CodexBCima.cima (L^[j] x)<2^J*x

theorem orbita (h : Certificado J x) (p : Admite x) : Acotada J x := by
  obtain ⟨b,g,l,w⟩ := h
  have u (i : ℕ) := CodexBCierreCima.dentro g p i
  refine ⟨?_,fun i=>(u i).2.2.trans_lt l⟩
  let s := antes {b+1} (78*J)
  have r (i : ℕ) : L^[i] x∈s := by
    obtain ⟨a,t,_⟩ := u i
    obtain ⟨d,e,q⟩ := CodexBPrimerExceso.hasta t
    exact anterior (mem_singleton.mpr e) (w _ a t _ e q)
  have f : s.card < (range (2^(78*J)+1)).card := by
    have z := cuesta {b+1} (78*J)
    rw [card_singleton,mul_one] at z
    rw [card_range]
    exact Nat.lt_succ_of_le z
  obtain ⟨i,m,j,n,v,t⟩ := exists_ne_map_eq_of_card_lt_of_maps_to f
    (f:=fun i=>L^[i] x) (fun i _=>r i)
  rw [mem_range] at m n
  have c (a b : ℕ) (q : b<a) (u : a≤2^(78*J)) (z : L^[a] x=L^[b] x) :
      ∃ i, i<2^(78*J) ∧ L^[i+1] x=x := by
    have e := Function.iterate_cancel total z
    obtain ⟨d,w'⟩ := Nat.exists_eq_succ_of_ne_zero (show a-b≠0 by omega)
    rw [w'] at e
    exact ⟨d,by omega,e⟩
  rcases lt_or_gt_of_ne v with a|a
  · exact c j i a (by omega) t.symm
  exact c i j a (by omega) t

theorem intervalo (l : 26*k≤J) (j : 0<J) (h : 78*J≤D)
    (w : ∀ x∈S, Escala D x ∧ Admite x ∧ ¬Acotada J x) :
    S.card*2^k≤(286*J+12)*2^D := by
  apply le_trans _ (cuenta l h)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro x p
  obtain ⟨e,t,a⟩ := w x p
  exact of_not_not (fun f=>a (orbita (certificado t e j h f) t))

theorem escala (l : 0<k) (h : 4056*k≤D)
    (w : ∀ x∈S, Escala D x ∧ Admite x ∧ ¬Acotada (52*k) x) :
    S.card*2^k≤14884*2^D := by
  have u := intervalo (k:=k+k) (J:=52*k) (D:=D) (by omega) (by omega) (by omega) w
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^k by positivity)
  rw [pow_add,←mul_assoc] at u
  have z := Nat.lt_pow_self (n:=k) (a:=2) (by decide)
  exact u.trans (by rw [mul_right_comm (14884:ℕ)];exact Nat.mul_le_mul_right _ (by omega))

theorem acumulado (l : 0<k) (D : ℕ)
    (w : ∀ x∈S, x<2^D ∧ Admite x ∧ ¬Acotada (52*k) x) :
    S.card*2^k≤2^(4057*k)+14884*2^D := by
  induction D generalizing S with
  | zero =>
    have e : S ⊆ range 1 := by
      intro x t
      exact mem_range.mpr (by have := (w x t).1;simpa using this)
    have u := card_le_card e
    rw [card_range] at u
    have a : 2^k≤2^(4057*k) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul u a).trans (by rw [one_mul];omega)
  | succ D ih =>
    by_cases h : 4056*k≤D
    · let P := S.filter (fun x=>x<2^D)
      let Q := S.filter (fun x=>2^D≤x)
      have p := ih (S:=P) (fun x t=>⟨(mem_filter.mp t).2,(w x (mem_filter.mp t).1).2⟩)
      have q := escala l h (S:=Q) (by
        intro x t
        obtain ⟨f,g⟩ := mem_filter.mp t
        obtain ⟨e,a⟩ := w x f
        exact ⟨⟨g,by rwa [add_comm]⟩,a⟩)
      have a : S ⊆ P ∪ Q := by
        intro x t
        rcases lt_or_ge x (2^D) with u|u
        · exact mem_union.mpr (.inl (mem_filter.mpr ⟨t,u⟩))
        exact mem_union.mpr (.inr (mem_filter.mpr ⟨t,u⟩))
      have z := Nat.mul_le_mul_right (2^k) ((card_le_card a).trans (card_union_le _ _))
      rw [add_mul] at z
      rw [pow_succ]
      omega
    have t : S ⊆ range (2^(D+1)) := fun x g=>mem_range.mpr (w x g).1
    have u := Nat.mul_le_mul_right (2^k) (card_le_card t)
    rw [card_range,←pow_add] at u
    exact u.trans ((Nat.pow_le_pow_right (by decide) (by omega : D+1+k≤4057*k)).trans
      (by omega))

theorem global (l : 0<k) (h : 2^(4057*k)≤N)
    (w : ∀ x∈S, x<N ∧ Admite x ∧ ¬Acotada (52*k) x) :
    S.card*2^k≤29770*N := by
  have a : ∃ d, N≤2^d := ⟨N,(Nat.lt_pow_self (by decide)).le⟩
  let d := Nat.find a
  have u : N≤2^d := Nat.find_spec a
  have r : 2^d≤2*N := by
    by_cases z : d=0
    · have : 0<2^(4057*k) := by positivity
      rw [z,pow_zero];omega
    have q : ¬N≤2^(d-1) := Nat.find_min a (show d-1<d by omega)
    have v : 2^d=2*2^(d-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
    omega
  have c := acumulado l d (S:=S)
    (fun x t=>⟨(w x t).1.trans_le u,(w x t).2⟩)
  omega

theorem caminos_infinitos (l : 0<k) (h : 2^(4057*k)≤N)
    (w : ∀ x∈S, x<N ∧ Admite x ∧ ¬Vuelve x) :
    S.card*2^k≤29770*N := by
  refine global l h ?_
  intro x g
  obtain ⟨r,p,t⟩ := w x g
  exact ⟨r,p,fun ⟨⟨i,_,q⟩,_⟩=>t ⟨i,q⟩⟩

end CodexBProporcionL

#print axioms CodexBProporcionL.orbita
#print axioms CodexBProporcionL.intervalo
#print axioms CodexBProporcionL.escala
#print axioms CodexBProporcionL.acumulado
#print axioms CodexBProporcionL.global
#print axioms CodexBProporcionL.caminos_infinitos
