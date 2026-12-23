import CodexBTroncoPar

/- Codex B · Cantidad de caminos al fijar el peso y la fecha.
   De k elecciones binarias se permiten hasta r elecciones de coste
   seis. Las demás cuestan a lo sumo cuatro. -/
namespace CodexBRamasPares
open Salidas Reinicios CodexBDosEntradas CodexBTroncoPar Finset
variable {x y z k r s a b d t h : ℕ}

def cuenta : ℕ → ℕ → ℕ
  | 0,_ => 1
  | _+1,0 => 1
  | k+1,r+1 => cuenta k r + cuenta k (r+1)

theorem llena (l : k≤r) : cuenta k r=2^k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    cases r with
    | zero => omega
    | succ r => rw [cuenta,ih (by omega),ih (by omega),pow_succ];omega

theorem complementos (l : r+s+1=k) : cuenta k r + cuenta k s=2^k := by
  induction k generalizing r s with
  | zero => omega
  | succ k ih =>
    have extremo (k : ℕ) : cuenta (k+1) 0+cuenta (k+1) k=2^(k+1) := by
      induction k with
      | zero => rfl
      | succ k w =>
        simp only [cuenta] at w ⊢
        rw [llena (le_rfl : k≤k),llena (Nat.le_succ k),pow_succ 2 (k+1),pow_succ 2 k]
        rw [pow_succ] at w
        omega
    rcases Nat.eq_zero_or_pos r with rfl|a
    · rw [show s=k by omega,extremo]
    rcases Nat.eq_zero_or_pos s with rfl|b
    · rw [show r=k by omega,add_comm,extremo]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    have q := ih (r:=r) (s:=s+1) (by omega)
    have u := ih (r:=r+1) (s:=s) (by omega)
    simp only [cuenta]
    rw [pow_succ]
    omega

theorem mitad (h t : ℕ) : 2^(2*h)≤cuenta (2*h+1+t) (h+t) := by
  induction t with
  | zero =>
    have q := complementos (k:=2*h+1) (r:=h) (s:=h) (by omega)
    rw [pow_succ] at q
    simp only [add_zero]
    omega
  | succ t ih =>
    rw [←add_assoc,←add_assoc h,cuenta]
    omega

theorem mas (p : Paso x a y) (e : a≤d) (u : 2*(k+1)≤d-a)
    (w : Entra y k (d-a) z) : Entra x (k+1) d z := by
  have g : 3^(k+1)≤2^(d-a) :=
    le_trans (Nat.pow_le_pow_left (by decide : 3≤2^2) _)
      (by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) u)
  exact (Nat.sub_add_cancel e) ▸ extiende p w g

theorem con_inicio {Q : ℕ → Prop} {B : ℕ} (g : 8≤B)
    (c : ∀ x d, x%3≠0 → B≤d → ∃ z, Entra x 1 d z ∧ Q z)
    (u : x%3≠0) (l : 4*k+2*r+B≤d) :
    ∃ S : Finset ℕ, cuenta k r≤S.card ∧ ∀ z∈S, Entra x (k+1) d z ∧ Q z := by
  induction k generalizing x d r with
  | zero =>
    obtain ⟨z,w⟩ := c x d u (by omega)
    exact ⟨{z},by rw [cuenta,card_singleton],fun y v=>by rw [mem_singleton.mp v];exact w⟩
  | succ k ih =>
    obtain ⟨a,b,y,z,p,q,m,v,t,_,_⟩ := dos u
    obtain ⟨S,n,f⟩ := ih p.sigue (r:=r) (d:=d-a) (by omega)
    have paso (w : ℕ) (e : w∈S) : Entra x (k+1+1) d w ∧ Q w :=
      ⟨mas p (by omega) (by omega) (f _ e).1,(f _ e).2⟩
    cases r with
    | zero =>
      refine ⟨S,?_,paso⟩
      cases k <;> simp only [cuenta] at n ⊢ <;> exact n
    | succ r =>
      obtain ⟨R,w,s⟩ := ih q.sigue (r:=r) (d:=d-b) (by omega)
      have a : Disjoint S R := by
        rw [disjoint_left]
        intro i j e
        exact separa (s _ e).1.2.1 (s _ e).1.2.2.1 q.impar (by omega) (f _ j).1.2.2.1
      refine ⟨S∪R,by rw [cuenta,card_union_of_disjoint a];omega,?_⟩
      intro i j
      rcases mem_union.mp j with e|e
      · exact paso i e
      exact ⟨mas q (by omega) (by omega) (s _ e).1,(s _ e).2⟩

theorem grupo (u : x%3≠0) (l : 4*k+2*r+8≤d) :
    ∃ S : Finset ℕ, cuenta k r≤S.card ∧ ∀ z∈S, Entra x (k+1) d z := by
  obtain ⟨S,t,w⟩ := con_inicio (Q:=fun _=>True) le_rfl (fun x d g v=>by
    obtain ⟨z,p⟩ := arranque g v
    exact ⟨z,p,trivial⟩) u l
  exact ⟨S,t,fun z h=>(w z h).1⟩

theorem aumenta (k r : ℕ) : cuenta k r≤cuenta (k+1) r := by
  cases r with
  | zero => cases k <;> simp [cuenta]
  | succ r => rw [cuenta];omega

theorem sobran (u : 2*h+1≤k) : 4^h≤cuenta k h := by
  induction k, u using Nat.le_induction with
  | base => simpa [pow_mul] using mitad h 0
  | succ k _ ih => exact ih.trans (aumenta _ _)

theorem muchas (u : x%3≠0) (l : 10*h+12+6*t≤d) :
    ∃ S : Finset ℕ, 4^h≤S.card ∧ ∀ z∈S, Entra x (2*h+2+t) d z := by
  obtain ⟨S,g,f⟩ := grupo u (k:=2*h+1+t) (r:=h+t) (d:=d) (by omega)
  refine ⟨S,?_,by rwa [show 2*h+2+t=2*h+1+t+1 by omega]⟩
  exact le_trans (by rw [pow_mul];exact le_rfl : 4^h≤2^(2*h)) ((mitad h t).trans g)

end CodexBRamasPares

#print axioms CodexBRamasPares.complementos
#print axioms CodexBRamasPares.mitad
#print axioms CodexBRamasPares.grupo
#print axioms CodexBRamasPares.muchas
