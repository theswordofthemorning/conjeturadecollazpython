import CodexBPrimeraBanda

/- Codex B · Lectura acotada. El primer contador pone un tope
   al viaje hasta la banda. El segundo acota los unos después
   de los cuatro obligatorios. -/
namespace CodexBLectorDeBanda
open Salidas (T iterar)
open Reinicios (peso)
open CodexBVisita (paso)
open CodexBPrimeraBanda (entrada signo cierre)
attribute [local irreducible] T iterar peso
variable {x y d i a n m j : ℕ}
set_option maxHeartbeats 1800000

abbrev Test := ℕ → Bool
def bifurca (f g : Test) (x : ℕ) : Bool := if x%2=0 then f (T x) else g (T x)
def si : Test := fun _=>true
def no : Test := fun _=>false
def par : Test := bifurca si no

def termina : ℕ → Test
  | 0 => no
  | m+1 => bifurca par (termina m)

def obliga (f : Test) : ℕ → Test
  | 0 => f
  | n+1 => bifurca no (obliga f n)

def bloque (m : ℕ) := obliga (termina m) 4

def busca (F : Test) : ℕ → ℕ → ℕ → Test
  | 0,p,q => if p<2*q then F else no
  | n+1,p,q => if p<2*q then F else
    bifurca (busca F n p (2*q)) (busca F n (3*p) (2*q))

def racha (a x : ℕ) := 2^a∣x+1 ∧ 4∣iterar a x

theorem uno : racha (a+1) x ↔ x%2=1 ∧ racha a (T x) := by
  have d (g : x%2=1) : 2*(T x+1)=3*(x+1) := by rw [T,ite_eq_right (by omega)];omega
  rw [racha,racha,pow_succ' 2,iterar]
  constructor
  · rintro ⟨v,t⟩
    have e : 2∣x+1 := dvd_trans (dvd_mul_right _ _) v
    have g : x%2=1 := by omega
    refine ⟨g,(mul_dvd_mul_iff_left (by decide : (2:ℕ)≠0)).mp ?_,t⟩
    rw [d g]
    exact dvd_mul_of_dvd_right v _
  rintro ⟨g,v,t⟩
  rw [←pow_succ' 2]
  refine ⟨(Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left ?_,t⟩
  rw [←d g,pow_succ' 2]
  exact Nat.mul_dvd_mul_left _ v

theorem cero : racha 0 x ↔ x%2=0 ∧ (T x)%2=0 := by
  simp only [racha,pow_zero,one_dvd,true_and,iterar,T]
  split_ifs <;> omega

theorem termina_lee (m x : ℕ) : termina m x=true ↔ ∃ a<m, racha a x := by
  induction m generalizing x with
  | zero => simp [termina,no]
  | succ m ih =>
    rw [termina,bifurca]
    by_cases e : x%2=0
    · rw [ite_eq_left e,par,bifurca,si,no]
      constructor
      · intro t;exact ⟨0,by omega,cero.mpr ⟨e,by split_ifs at t with k;exact k⟩⟩
      rintro ⟨_|a,_,f⟩
      · rw [ite_eq_left (cero.mp f).2]
      have := (uno.mp f).1
      omega
    rw [ite_eq_right e,ih]
    constructor
    · rintro ⟨a,h,t⟩;exact ⟨a+1,by omega,uno.mpr ⟨by omega,t⟩⟩
    rintro ⟨_|a,h,t⟩
    · exact (e (cero.mp t).1).elim
    exact ⟨a,by omega,(uno.mp t).2⟩

theorem obliga_lee (n m x : ℕ) : obliga (termina m) n x=true ↔
    ∃ a, n≤a ∧ a<n+m ∧ racha a x := by
  induction n generalizing x with
  | zero => simp [obliga,termina_lee]
  | succ n ih =>
    rw [obliga,bifurca]
    constructor
    · intro h
      have e : x%2≠0 := by intro e;rw [ite_eq_left e,no] at h;contradiction
      rw [ite_eq_right e,ih] at h
      obtain ⟨a,l,v,t⟩ := h
      exact ⟨a+1,by omega,by omega,uno.mpr ⟨by omega,t⟩⟩
    rintro ⟨_|a,l,v,t⟩
    · omega
    obtain ⟨g,f⟩ := uno.mp t
    rw [ite_eq_right (by omega : x%2≠0),ih]
    exact ⟨a,by omega,by omega,f⟩

theorem bloque_lee : bloque m x=true ↔ ∃ a<4+m, cierre a x := by
  rw [bloque,obliga_lee]
  exact ⟨fun ⟨a,g,h,f⟩=>⟨a,h,g,f⟩,fun ⟨a,h,g,f⟩=>⟨a,g,h,f⟩⟩

theorem queda (h : 3^peso j y<2^(j+1)) : entrada j d y ↔ d=j := by
  refine ⟨fun a=>?_,fun e=>by subst d;exact ⟨le_rfl,h,fun _ _ _=>by omega⟩⟩
  obtain ⟨l,_,p⟩ := a
  by_contra v
  exact h.not_ge (p j le_rfl (by omega))

theorem avanza (h : ¬3^peso j y<2^(j+1)) : entrada j d y ↔ entrada (j+1) d y := by
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨by by_contra! l;rw [show j=d by omega] at h;contradiction,b,
      fun i u v=>c i (by omega) v⟩
  rintro ⟨a,b,c⟩
  refine ⟨by omega,b,fun i l v=>?_⟩
  rcases eq_or_lt_of_le l with rfl|g
  · exact le_of_not_gt h
  exact c _ g v

theorem busca_lee (F : Test) (n j y : ℕ) :
    busca F n (3^peso j y) (2^j) (iterar j y)=true ↔
    ∃ d≤j+n, entrada j d y ∧ F (iterar d y)=true := by
  induction n generalizing j with
  | zero =>
    rw [busca,←pow_succ' 2]
    split_ifs with h
    · simp only [queda h,add_zero]
      exact ⟨fun t=>⟨j,le_rfl,rfl,t⟩,fun ⟨d,_,e,t⟩=>by rwa [←e]⟩
    simp only [no,avanza h]
    exact ⟨fun t=>by contradiction,fun ⟨_,l,g,_⟩=>by have := g.1;omega⟩
  | succ n ih =>
    rw [busca,←pow_succ' 2]
    split_ifs with h
    · simp only [queda h]
      exact ⟨fun t=>⟨j,by omega,rfl,t⟩,fun ⟨d,_,e,t⟩=>by rwa [←e]⟩
    have k : bifurca (busca F n (3^peso j y) (2^(j+1)))
        (busca F n (3*3^peso j y) (2^(j+1))) (iterar j y) =
        busca F n (3^peso (j+1) y) (2^(j+1)) (iterar (j+1) y) := by
      rw [bifurca,paso,Cota.sumaPeso,peso,peso,add_zero,pow_add 3]
      rcases show iterar j y%2=0 ∨ iterar j y%2=1 by omega with e|e
      · rw [ite_eq_left e,e,pow_zero,mul_one]
      rw [ite_eq_right (by omega),e,pow_one,mul_comm 3]
    rw [k,ih,show j+1+n=j+n.succ by omega]
    simp only [avanza h]

theorem lectura (n m j y : ℕ) :
    busca (bloque m) n (3^peso j y) (2^j) (iterar j y)=true ↔
    ∃ d≤j+n, ∃ a<4+m, signo j d a y := by
  rw [busca_lee]
  simp only [bloque_lee,signo]
  exact ⟨fun ⟨d,h,t,a,l,g⟩=>⟨d,h,a,l,t,g⟩,fun ⟨d,h,a,l,t,g⟩=>⟨d,h,t,a,l,g⟩⟩

end CodexBLectorDeBanda
#print axioms CodexBLectorDeBanda.uno
#print axioms CodexBLectorDeBanda.bloque_lee
#print axioms CodexBLectorDeBanda.lectura
#print axioms CodexBLectorDeBanda.busca_lee
