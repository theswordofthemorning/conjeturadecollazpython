import CodexBRectanguloDeDosCasillas
import CodexBImpulsoDelUltimo

/- Codex B · La pendiente del prefijo y la de la reunión bastan
   para todo el tramo. Cotas enteras del término independiente. -/
namespace CodexBProlongaLaAltura
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBResiduoTrazo (modulo avanza)
open CodexBUltimoBrazo (V)
open CodexBImpulsoDelUltimo (racha)
open CodexBPaso (quitar_pares)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {n j r w y x a b t : ℕ}
set_option maxHeartbeats 1900000

def altas (j y : ℕ) := ∀ i, 0 < i → i≤j → 2^i<3^peso i y
def rampa (j a b y x : ℕ) :=
    3^a*(iterar j y+1)=2^a*(2^b*V x+1)

theorem hereda (g : altas j r) (n t : ℕ) : altas j (r+modulo j n*t) := by
  intro i p h
  rw [show modulo j n*t=2^i*(2^(j-i)*(3^n*t)) by
     rw [modulo,mul_assoc,←mul_assoc (2^i),←pow_add,Nat.add_sub_of_le h],(alzar _ _ _).2]
  exact g i p h

theorem minimo (h : altas j y) : 2^j≤3^peso j y := by
  rcases eq_zero_or_pos j with rfl|e
  · rw [pow_zero];exact Nat.one_le_pow _ _ (by decide)
  exact (h j e le_rfl).le

theorem coste (h : altas j y) :
    2^j*(iterar j y+1)≤3^peso j y*(y+j+1) := by
  induction j with
  | zero => simp [iterar,peso]
  | succ i ih =>
    have g : altas i y := fun n a b=>h n a (by omega)
    have c := ih g
    have v := minimo g
    clear h
    have t : iterar (i+1) y=T (iterar i y) := by
      rw [sumar,show ∀ z, iterar 1 z=T z from fun _=>by rw [iterar,iterar]]
    rw [t,Cota.sumaPeso,pow_add 3,pow_succ' 2,mul_assoc,
        show y+i.succ+1=y+i+1+1 by omega,mul_add _ (y+i+1) 1,mul_one]
    by_cases p : iterar i y%2=0
    · have z : 2*T (iterar i y)=iterar i y := by rw [T,ite_eq_left p];omega
      rw [show peso 1 (iterar i y)=0 by rw [peso,peso,p],pow_zero,mul_one]
      have m : 2*(2^i*(T (iterar i y)+1))=2^i*(iterar i y+1)+2^i := by
        rw [mul_left_comm 2,mul_add,z];ring
      omega
    have z : 2*T (iterar i y)+2=3*(iterar i y+1) := by rw [T,ite_eq_right p];omega
    rw [show peso 1 (iterar i y)=1 by rw [peso,peso];omega,pow_one]
    calc
      _ = 3*(2^i*(iterar i y+1)) := by
        rw [mul_left_comm 2,mul_add,mul_one,z];ring
      _ ≤ 3*(3^peso i y*(y+i+1)) := Nat.mul_le_mul_left _ c
      _ ≤ _ := by rw [mul_comm (3^peso i y) 3,←mul_assoc 3];omega

theorem subida (f : rampa j a b y x) :
    2^a∣iterar j y+1 ∧ iterar (j+a) y=2^b*V x ∧ peso (j+a) y=peso j y+a := by
  have v : 2^a∣iterar j y+1 :=
    (Nat.Coprime.pow a a (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
      ⟨_,f⟩
  obtain ⟨k,e⟩ := v
  cases k with
  | zero => simp at e
  | succ t =>
    have m := CodexBTestigoPrecio.unos a t
    rw [←e,Nat.add_sub_cancel] at m
    unfold rampa at f
    rw [e,mul_left_comm,←m.1] at f
    have c := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a) f
    rw [sumar,Cota.sumaPeso,m.2]
    exact ⟨⟨_,e⟩,by omega,rfl⟩

theorem cita (f : rampa j a b y x) (o : x%2=1) :
    iterar (j+a+b) y=V x ∧ peso (j+a+b) y=peso j y+a ∧
    iterar (j+a+b+1) y=T x := by
  obtain ⟨_,v,m⟩ := subida f
  have g := quitar_pares b (V x)
  have z : T (V x)=T x := by rw [T,T,V];split_ifs <;> omega
  rw [sumar,Cota.sumaPeso,v,g.1,g.2,m,add_zero,
      sumar (j+a+b) 1,sumar (j+a) b,v,g.1]
  exact ⟨rfl,rfl,by rw [iterar,z,iterar]⟩

theorem extiende (h : altas j y) (f : rampa j a b y x)
    (d : 2^(j+a+b+1)<3^(peso j y+a)) : altas (j+a+b+1) y := by
  intro i p c
  rcases le_or_gt i j with g|g
  · exact h i p g
  obtain ⟨v,_,w⟩ := subida f
  rcases le_or_gt i (j+a) with l|l
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le g.le
    rw [Cota.sumaPeso,(racha v (i:=k) (by omega)).2,pow_add,pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt (minimo h)
      (Nat.pow_lt_pow_left (by decide) (by omega : k≠0)) (by positivity)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [Cota.sumaPeso,w]
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) c)
    (d.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem supera (h : altas j y) (v : 0<y) (i : ℕ) (p : 0 < i) (l : i≤j) : y < iterar i y :=
  Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right (h i p l) v).trans_le (BasesPadres.cota i y))

end CodexBProlongaLaAltura
#print axioms CodexBProlongaLaAltura.coste
#print axioms CodexBProlongaLaAltura.subida
#print axioms CodexBProlongaLaAltura.cita
#print axioms CodexBProlongaLaAltura.extiende
#print axioms CodexBProlongaLaAltura.supera
