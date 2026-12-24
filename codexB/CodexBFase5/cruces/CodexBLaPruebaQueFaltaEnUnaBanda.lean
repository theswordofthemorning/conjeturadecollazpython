import CodexBLaHuellaDeOtraClase
import CodexBRepresentantesFinitos

/- Codex B · R299. Una sola subfamilia y franjas aisladas.
   Cada ensayo usa sólo palabras finitas. No se fija por
   adelantado cuánto texto hay que leer para la reunión. -/
namespace CodexBLaPruebaQueFaltaEnUnaBanda
open Finset Classical
open CodexBCopiaDeTodosLosConos (banda miembros)
open CodexBTamanoEnCadaFranja (Cota tres Grande noventa_uno)
open CodexBLaHuellaDeOtraClase (QuedaUna faltan huella)
open CodexBEncuentroDieciseis (viajero)
open CodexBMapasEnLosPadres (Contacto completo seguro)
open CodexBRepresentantesFinitos (positiva)
open IgualdadIdentitaria (Identicos Collatz llega_a_1_iff identicos_trans identicos_symm)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {M a m Y y k p q K L : ℕ}
set_option maxHeartbeats 1950000

def bits (Y : ℕ) := Nat.log 2 (2*Y)+1
def Desde (Y y k : ℕ) := viajero y ∧ y<2^bits Y ∧ 37*(bits Y+2)≤k
noncomputable def libres (M a m Y y k : ℕ) :=
  faltan (banda M a m Y) (fun x=>¬Contacto x y k)

def Ensayos (M a m p q : ℕ) :=
  ∀ B R : ℕ, ∃ Y y k, R<Y ∧ Desde Y y k ∧ B*(libres M a m Y y k)^q < Y^p

theorem situacion (d : 589824∣M) (r : viajero a) {x : ℕ} (g : x∈banda M a m Y) :
    viajero x ∧ x<2^bits Y := by
  obtain ⟨u,f⟩ := mem_filter.mp g
  have b := Nat.mod_mod_of_dvd x d
  rw [f.1] at b
  refine ⟨?_,(mem_range.mp u).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) _)⟩
  unfold viajero
  rw [←b]
  exact r

theorem vale (d : 589824∣M) (r : viajero a) (s : Desde Y y k) :
    QuedaUna (banda M a m Y) (fun x=>¬Contacto x y k) := by
  intro x u z v h g
  obtain ⟨p,l⟩ := situacion d r u
  obtain ⟨q,b⟩ := situacion d r v
  exact identicos_trans (seguro p s.1 l s.2.1 s.2.2 (not_not.mp h))
    (identicos_symm (seguro q s.1 b s.2.1 s.2.2 (not_not.mp g)))

theorem separados (g : Cota p q K L) (o : 0<L) (c : 0<M) (u : 0<m)
    (d : 589824∣M) (h : ¬Collatz) :
    ∃ B R : ℕ, ∀ Y>R, ∀ a<M, viajero a → ∀ y k, Desde Y y k →
    Y^p < B*(libres M a m Y y k)^q := by
  obtain ⟨B,R,v⟩ := huella g o c u h
  exact ⟨B,R,fun Y t _ l r _ _ s=>v Y t _ l _ (vale d r s)⟩

theorem vacia {s : Finset ℕ} {F : ℕ → Prop} (g : ∀ x∈s, ¬F x) : faltan s F=0 := by
  unfold faltan
  rw [card_eq_zero,filter_eq_empty_iff]
  exact g

theorem completa (h : Collatz) (d : 589824∣M) (r : viajero a) (t : a<Y) (m : ℕ) :
    ∃ k, Desde Y a k ∧ libres M a m Y a k=0 := by
  obtain ⟨n,l,e⟩ := completo (bits Y)
  have b : a<2^bits Y := lt_trans (by omega : a<2*Y)
    (Nat.lt_pow_succ_log_self (by decide : 1<2) _)
  refine ⟨n,⟨r,b,l⟩,?_⟩
  unfold libres
  apply vacia
  intro x f g
  obtain ⟨p,v⟩ := situacion d r f
  exact g ((e n le_rfl x v a b p r).mpr
    (identicos_trans ((llega_a_1_iff _).mp (h _ (positiva p)))
      (identicos_symm ((llega_a_1_iff _).mp (h _ (positiva r))))))

theorem equivale (g : Cota p q K L) (o : 0<L) (q0 : 0<q) (u : 0<m)
    (d : 589824∣M) (r : viajero a) (l : a<M) :
    Collatz ↔ Ensayos M a m p q := by
  constructor
  · intro h B R
    obtain ⟨k,v,t⟩ := completa h d r (by omega : a<a+R+1) m
    exact ⟨_,_,_,by omega,v,by rw [t,zero_pow q0.ne',mul_zero];positivity⟩
  intro t
  by_contra h
  obtain ⟨B,R,v⟩ := separados g o (by omega) u d h
  obtain ⟨Y,y,k,b,s,p⟩ := t B R
  exact (v _ b _ l r _ _ s).not_ge p.le

theorem pequeno (u : 0<m) (d : 589824∣M) (r : viajero a) (l : a<M) :
    Collatz ↔ Ensayos M a m 3 5 :=
  equivale tres (by decide) (by decide) u d r l

theorem grande {v : ℕ → ℕ} (h : Grande v) (u : 0<m)
    (d : 589824∣M) (r : viajero a) (l : a<M) :
    Collatz ↔ Ensayos M a m 91 100 :=
  equivale (noventa_uno h) (by decide) (by decide) u d r l

end CodexBLaPruebaQueFaltaEnUnaBanda
#print axioms CodexBLaPruebaQueFaltaEnUnaBanda.situacion
#print axioms CodexBLaPruebaQueFaltaEnUnaBanda.vale
#print axioms CodexBLaPruebaQueFaltaEnUnaBanda.separados
#print axioms CodexBLaPruebaQueFaltaEnUnaBanda.completa
#print axioms CodexBLaPruebaQueFaltaEnUnaBanda.equivale
#print axioms CodexBLaPruebaQueFaltaEnUnaBanda.pequeno
#print axioms CodexBLaPruebaQueFaltaEnUnaBanda.grande

