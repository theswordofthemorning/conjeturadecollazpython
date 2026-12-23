import CodexBColaDeLaBanda

/- Codex B · Aceptación con plazo finito para cada entero.
   Las dos lecturas parciales certifican aciertos y fallos. -/
namespace CodexBDecisionDeLaBanda
open Salidas (T iterar)
open Reinicios (peso)
open CodexBLectorDeBanda (Test bifurca si par obliga busca busca_lee racha uno cero lectura)
open CodexBCuentaDeLaBanda (unos ley todos rama seguir par_ley)
open CodexBColaDeLaBanda (lee prueba)
open CodexBProlongaLaAltura (altas)
open CodexBPrimeraBanda (entrada cierre signo Acierto aplica grande)
open Finset
attribute [local irreducible] T iterar peso
variable {d e m n j a y x : ℕ}
set_option maxHeartbeats 1800000

def abre : ℕ → Test
  | 0 => si
  | m+1 => bifurca par (abre m)
def rechaza (m : ℕ) : Test := fun x=> !(obliga (abre m) 4 x)
def usa (j y : ℕ) := ∃ d a, signo j d a y ∧ iterar d y<2*y ∧ 2^(d-j)≤y

theorem cuenta_abre (m n : ℕ) : ley (abre m) (n+(m+1)) ((2^m+1)*2^n) := by
  induction m with
  | zero =>
    rw [abre,pow_zero,show (1:ℕ)+1=2 by decide,←pow_succ']
    exact todos _
  | succ m ih =>
    have u := rama (par_ley (n+m)) ih
    rw [show 2^(n+m)+(2^m+1)*2^n=(2^(m+1)+1)*2^n by rw [pow_add,pow_succ];ring] at u
    exact u

theorem complementa {f : Test} (h : ley f n a) :
    ley (fun x=> !(f x)) n (2^n-a) := by
  intro z d p
  have v : (∑ i ∈ range (2^n), unos (fun x=> !(f x)) (z+d*i))+
      (∑ i ∈ range (2^n), unos f (z+d*i))=2^n := by
    rw [←sum_add_distrib]
    have uno (x : ℕ) : unos (fun y=> !(f y)) x+unos f x=1 := by
      by_cases c : f x=true <;> simp [unos,c]
    simp only [uno,sum_const,card_range,smul_eq_mul,mul_one]
  rw [h z d p] at v
  omega

theorem cuenta_rechaza (m n : ℕ) :
    ley (rechaza m) (n+(m+5)) ((2^(m+5)-(2^m+1))*2^n) := by
  rw [Nat.sub_mul,mul_comm (2^(m+5)),←pow_add]
  exact complementa (seguir 4 (cuenta_abre m n))

theorem concede (h : racha a x) (m : ℕ) : abre m x=true := by
  induction m generalizing a x with
  | zero => rfl
  | succ m ih =>
    rw [abre,bifurca]
    cases a with
    | zero =>
      have v := cero.mp h
      rw [ite_eq_left v.1,par,bifurca,ite_eq_left v.2];rfl
    | succ a =>
      obtain ⟨d,g⟩ := uno.mp h
      rw [ite_eq_right (by omega)]
      exact ih g

theorem exige (h : racha a x) (l : n≤a) (m : ℕ) :
    obliga (abre m) n x=true := by
  induction n generalizing a x with
  | zero => exact concede h m
  | succ n ih =>
    cases a with
    | zero => omega
    | succ a =>
      obtain ⟨d,g⟩ := uno.mp h
      rw [obliga,bifurca,ite_eq_right (by omega : x%2≠0)]
      exact ih g (by omega)

theorem unica (a : entrada j d y) (b : entrada j e y) : d=e := by
  rcases lt_trichotomy d e with v|v|v
  · exact (a.2.1.not_ge (b.2.2 d a.1 v)).elim
  · exact v
  exact (b.2.1.not_ge (a.2.2 e b.1 v)).elim

theorem falla (h : prueba (rechaza m) j n y=true) : ¬usa j y := by
  obtain ⟨d,_,e,v⟩ := (busca_lee _ n j y).mp h
  rintro ⟨d',a,⟨g,t,w⟩,_⟩
  obtain rfl := unica e g
  rw [rechaza,exige (show racha a (iterar d y) from w) t] at v
  contradiction

theorem acierta (e : altas j y) (v : 2^(j+n+1)*(j+n+1)≤y) (b : lee j n m y=true) :
    usa j y := by
  obtain ⟨d,l,a,_,t⟩ := (lectura n m j y).mp b
  have p : 2^(d+1)*(d+1)≤y := le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)) v
  exact ⟨d,a,t,grande e t.1 p,le_trans (Nat.pow_le_pow_right (by decide) (by omega : d-j≤d+1))
      (le_trans (Nat.le_mul_of_pos_right _ (by omega)) p)⟩

theorem seguro (e : altas j y) (h : usa j y) :
    ∃ d a, signo j d a y ∧ 2^(d-j)≤y ∧ Acierto d a y := by
  obtain ⟨d,a,g,b,l⟩ := h
  exact ⟨d,a,g,l,aplica e g b⟩

end CodexBDecisionDeLaBanda
#print axioms CodexBDecisionDeLaBanda.cuenta_rechaza
#print axioms CodexBDecisionDeLaBanda.falla
#print axioms CodexBDecisionDeLaBanda.acierta
#print axioms CodexBDecisionDeLaBanda.seguro
