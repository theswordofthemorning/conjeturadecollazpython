import CodexBLecturaCima

/- Codex B · Si no hay nuevo récord de precio desde la cima,
   se retira la primera entrada de la izquierda. -/
namespace CodexBCimaBaja
open Salidas Reinicios CodexBPrimerExceso CodexBRamasPrecio CodexBUmbralArbol
open CodexBTraslado CodexBLecturaCima CodexBEsperaPrecio CodexBPrimerRecord
variable {b p k K i x t B : ℕ}

def altura (b K k t : ℕ) := b+3^K*(2^k*t)
def larga (p k : ℕ) := 2^k*p

theorem margen {j : ℕ} (l : 0<j) (h : 3^peso j p≤2^j) :
    3^peso j p<2^j := by
  cases j with
  | zero => omega
  | succ i => exact h.lt_of_ne (CodexBPodaRecord.distinto _ _).symm

theorem tope (l : i≤k) (g : larga p k≤t) : iterar i p≤t :=
  (CodexBReservaCaja.cota p i).trans ((Nat.mul_le_mul_right p
    (Nat.pow_le_pow_right (by decide) l)).trans g)

theorem acota (z : altura b K k t=B) (g : larga (b+1) k≤t)
    (u : ∀ j<k, 3^peso j (b+1)≤2^j) :
    ∀ j<k, iterar j (B+1)≤B+1 := by
  intro j l
  by_cases q : j=0
  · rw [q,iterar]
  have d := margen (by omega : 0<j) (u j l)
  let r := 2^(k-j)*3^K*t
  have f : B+1=b+1+2^j*r := by
    rw [←z]
    unfold altura r
    rw [←mul_assoc (2^j),←mul_assoc (2^j),←pow_add,Nat.add_sub_of_le l.le]
    ring
  have e : iterar j (b+1) ≤ r :=
    (tope l.le g).trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [f,(alzar _ _ _).1]
  have h := Nat.mul_le_mul_right r d
  rw [Nat.succ_mul] at h
  omega

theorem llega (b K k t : ℕ) :
    iterar k (altura b K k t+1)=iterar k (b+1)+3^(K+peso k (b+1))*t := by
  rw [show altura b K k t+1=b+1+2^k*(3^K*t) by unfold altura;ring,
    (alzar _ _ _).1,pow_add]
  ring

theorem cabeza (w : Izquierda b i x) (h : b<K) (g : larga (b+1) k≤t) :
    Lider (altura b K k t) (altura b K k t+1) (F K (2^k*t) i x) := by
  have u : b<2^k*t := (Nat.lt_succ_self _).trans_le
    (((Nat.le_mul_of_pos_left _ (by positivity : 0<2^k)).trans g).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  exact (raiz (show Grande b K (2^k*t) from ⟨h,u⟩)).lider w

theorem pierde (w : Izquierda b i x) (h : b<K) (g : larga (b+1) k≤t)
    (m : 3^K*3^peso k (b+1) < paso K i x*2^k)
    (u : ∀ j<k, 3^peso j (b+1)≤2^j) :
    SaleDeLista (altura b K k t) (F K (2^k*t) i x) := by
  have a := cabeza w h g
  apply corta a (BasesPadres.positivo k _ (by omega : 0<altura b K k t+1)) _ rfl
    (acota rfl g u)
  rw [llega,pow_add,F,←mul_assoc (paso K i x)]
  have e := Nat.mul_le_mul_right t m
  rw [Nat.succ_mul] at e
  have := tope (le_refl k) g
  have := w.1.1.1
  omega

theorem sin_record (w : Izquierda b i x)
    (l : ∀ j, 3^peso j (b+1)≤2^j) : Lee b x := by
  let K := b+1
  have r : CodexBEntrada.Repite (b+1) :=
    (no_hay (by omega : 0<b+1) (by decide : 0<1) (r:=b+1)
      (by rw [one_mul];exact Nat.le_self_pow (by decide) (b+1))
      (fun j _=>by simpa using l j)).2
  obtain ⟨k,v⟩ := CodexBPrecioOrbita.cae (by omega) r (3^K)
  let M := larga (b+1) k
  have e : 0<M := by unfold M larga;positivity
  refine ⟨3^K*2^k*M,paso K i x*2^k*M,by positivity,?_⟩
  intro t p
  rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc]
  exact pierde w (by omega : b<K) (Nat.le_mul_of_pos_right M p)
    (v.trans_le (Nat.le_mul_of_pos_left _ (by unfold CodexBTraslado.paso;positivity)))
    (fun j _=>l j)

end CodexBCimaBaja

#print axioms CodexBCimaBaja.acota
#print axioms CodexBCimaBaja.pierde
#print axioms CodexBCimaBaja.sin_record
