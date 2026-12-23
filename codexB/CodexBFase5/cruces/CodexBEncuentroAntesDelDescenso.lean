import CodexBDosPadresEnAscenso

/- Codex B · Una V fija antes del primer descenso. El viajero
   mayor cae en la fecha 35. El menor está en el mismo punto
   en la 34 y todavía va por encima de su propio origen. -/
namespace CodexBEncuentroAntesDelDescenso
open Salidas (T iterar sumar)
open CodexBPrimerAscenso (Pico Alto Primera corta)
open CodexBDosSubidasUnaBajada (Par subidas antes cola)
open CodexBDosPadresEnAscenso (Padres clase)
attribute [local irreducible] T iterar Reinicios.peso QuinceMenos.pendientes
variable {i j x m y u k : ℕ}
set_option maxHeartbeats 1800000

def c (s : ℕ) := 951337+657*8192*s
def X (s : ℕ) := 4194304*c s-1
def Y (s : ℕ) := X s/2
def U (s : ℕ) := 3644282605621+(31381059609*657)*s

theorem datos (s : ℕ) : Padres (X s) ∧ Par (X s) 22 ∧
    iterar 22 (X s)=8192*U s ∧ Y s<U s ∧ U s<2*Y s ∧ 2*Y s+1=X s := by
  have e : X s+1=2^22*c s := by unfold X c;omega
  have a := ImparesSocio.racha e
  have t : iterar 22 (X s)=8192*U s := by unfold c at a;unfold U;omega
  refine ⟨clase (c:=c s) e (by unfold c Nat.ModEq;omega),
    ⟨by decide,⟨_,e⟩,by rw [t];omega⟩,t,?_⟩
  unfold U Y X c;omega

theorem divide (n u : ℕ) : iterar n (2^n*u)=u := by
  induction n with
  | zero => simp [iterar]
  | succ n h =>
    rw [iterar,pow_succ',mul_assoc,show T (2*(2^n*u))=2^n*u by
      unfold T;split <;> omega]
    exact h

theorem rampa (a : iterar m x=2^k*u) (b : i≤k) :
    iterar (m+i) x=2^(k-i)*u := by
  rw [sumar,a,show 2^k=2^i*2^(k-i) by rw [←pow_add,Nat.add_sub_of_le b],mul_assoc,divide]

theorem fechas (s : ℕ) : iterar 35 (X s)=U s ∧ iterar 34 (Y s)=U s := by
  obtain ⟨_,p,a,_⟩ := datos s
  have t : iterar 35 (X s)=U s := by
    simpa using rampa (m:=22) (k:=13) (u:=U s) a (by decide : 13≤13)
  exact ⟨t,(cola p (by decide : 22+1≤34)).1.symm.trans t⟩

theorem espera (s : ℕ) : Primera (X s) 35 ∧ Alto (Y s) 34 := by
  obtain ⟨_,p,a,b,g,h⟩ := datos s
  have e : Alto (X s) 34 := by
    intro i l t
    by_cases z : i≤22
    · exact corta (subidas p).1 _ l z
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 22 ≤ i)
    rw [rampa (m:=22) (k:=13) (u:=U s) a (by omega : j≤13)]
    have v := Nat.mul_le_mul_right (U s) (Nat.pow_le_pow_right
      (by decide : 0<2) (by omega : 1≤13-j))
    rw [pow_one] at v
    omega
  refine ⟨⟨by decide,e,by rw [(fechas s).1];omega⟩,?_⟩
  intro i l t
  by_cases w : i≤23
  · exact (antes p).2 i l w
  rcases eq_or_lt_of_le t with r|r
  · rw [r,(fechas s).2];exact b.le
  unfold Y
  rw [←(cola p (by omega : 22+1 ≤ i)).1]
  exact (show X s/2≤X s by omega).trans (e _ (by omega) (by omega))

theorem juntos (s : ℕ) (i : ℕ) : iterar (34+i) (Y s) = iterar i (U s) := by
  rw [sumar,(fechas s).2]

theorem paridad (s : ℕ) : Primera (Y s) 35 ↔ U s%2=0 := by
  obtain ⟨_,_,_,a,b,_⟩ := datos s
  have e : iterar 35 (Y s)<Y s ↔ U s%2=0 := by
    rw [CodexBVisita.paso,(fechas s).2,T];split <;> omega
  exact ⟨fun h=>e.mp h.2.2,fun h=>⟨by decide,(espera s).2,e.mpr h⟩⟩

end CodexBEncuentroAntesDelDescenso
#print axioms CodexBEncuentroAntesDelDescenso.datos
#print axioms CodexBEncuentroAntesDelDescenso.divide
#print axioms CodexBEncuentroAntesDelDescenso.rampa
#print axioms CodexBEncuentroAntesDelDescenso.fechas
#print axioms CodexBEncuentroAntesDelDescenso.espera
#print axioms CodexBEncuentroAntesDelDescenso.juntos
#print axioms CodexBEncuentroAntesDelDescenso.paridad
