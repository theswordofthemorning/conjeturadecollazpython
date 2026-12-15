/- Tritonas. Se corta después del último impar que sobra.
   El resto de peso k+1 se traslada a una llegada ordinaria a uno. -/
import Potencias
import Vigentes
namespace TresMarcas.Ultimo.Potencias
open Salidas Reinicios

def Cola (k w : Nat) :=
  iterar (2*k) w=1 ∧ Reinicios.peso (2*k) w=k+1

theorem frontera {j v m : Nat} (a : iterar j v=1+3^m) (b : m<Reinicios.peso j v) :
    ∃ i l w, i+1+l=j ∧ iterar i v%2=1 ∧ T (iterar i v)=2^l+w ∧
      0<w ∧ iterar l w=1 ∧ Reinicios.peso l w=m := by
  induction j generalizing v with
  | zero => simp only [Reinicios.peso] at b; omega
  | succ j ih =>
    rw [iterar] at a
    rw [Reinicios.peso] at b
    by_cases t : m<Reinicios.peso j (T v)
    · obtain ⟨i,l,w,u,g,c,f⟩ := ih a t
      exact ⟨i+1,l,w,by omega,g,c,f⟩
    have e : Reinicios.peso j (T v)=m := by omega
    have gt : 2^j<T v := by
      apply Nat.lt_of_not_ge
      intro u
      have g := cota (b:=1) (j:=j) (x:=T v) (by omega)
      rw [a,e] at g
      omega
    have f : T v=T v-2^j+2^j*1 := by omega
    have h := alzar j (T v-2^j) 1
    rw [←f,e,a,Nat.mul_one (3^_)] at h
    have u := h.1
    rw [←h.2] at u
    exact ⟨0,j,T v-2^j,by omega,by rw [iterar]; omega,by rw [iterar]; omega,
      by omega,by omega,by omega⟩

theorem completa {l w k : Nat} (h : l≤2*k) (f : iterar l w=1)
    (p : Reinicios.peso l w=k+1) : Cola k (2^(2*k-l)*w) := by
  let d := 2*k-l
  have aux (n : Nat) : iterar (n+l) (2^n*w)=1 ∧ Reinicios.peso (n+l) (2^n*w)=k+1 := by
    induction n with
    | zero => simpa using And.intro f p
    | succ n ih =>
      rw [show n+1+l=n+l+1 by omega,Nat.pow_succ',Nat.mul_assoc,iterar,Reinicios.peso,
        Salidas.paso (2^n*w) (Or.inl rfl),show 2*(2^n*w)%2=0 by omega,Nat.zero_add]
      exact ih
  have g := aux d
  rw [show d+l=2*k by unfold d; omega] at g
  exact g

theorem reconstruye {k j v : Nat} (a : iterar j v=1+3^(k+1)) (b : v≤2^j)
    (hj : j≤2*k+1) :
    ∃ i l w, i+1+l=j ∧ iterar i v%2=1 ∧ T (iterar i v)=2^l+w ∧
      0<w ∧ Cola k (2^(2*k-l)*w) := by
  have g := cota (b:=1) (j:=j) (x:=v) (by omega)
  have t : k+1<Reinicios.peso j v := by
    apply Nat.lt_of_not_ge
    intro h
    have f := Nat.pow_le_pow_right (by decide : 0<3) h
    omega
  obtain ⟨i,l,w,d,p,r,h,e,c⟩ := frontera a t
  exact ⟨i,l,w,d,p,r,h,completa (by omega) e c⟩

theorem acota {k w : Nat} (e : Cola k w) : 3^(k+1)*w≤2^(2*k) := by
  have p := Vigentes.pendiente (2*k) w
  rwa [e.1,e.2,Nat.mul_one] at p

theorem dosMas {k w : Nat} (e : Cola k w) : Cola (k+1) w := by
  have aux (n x : Nat) : Reinicios.peso (n+2) x =
      Reinicios.peso n x + Reinicios.peso 2 (iterar n x) := by
    induction n generalizing x with
    | zero => simp [Reinicios.peso,iterar]
    | succ n ih =>
      rw [show n+1+2=n+2+1 by omega,Reinicios.peso,ih]
      exact (Nat.add_assoc _ _ _).symm
  unfold Cola
  rw [show 2*(k+1)=2*k+2 by omega,sumar,aux,e.1,e.2]
  exact ⟨rfl,rfl⟩

theorem extiende {k w : Nat} (e : Cola k w) (n : Nat) (g : k≤n) : Cola n w := by
  induction n with
  | zero => rwa [show 0=k by omega]
  | succ n ih =>
    by_cases f : k=n+1
    · rwa [←f]
    exact dosMas (ih (by omega))

def cumple (k w : Nat) : Bool := iterar (2*k) w == 1 && Reinicios.peso (2*k) w == k+1

set_option maxHeartbeats 10000000 in
theorem finito : (List.range 141).all (fun w => !cumple 21 w) = true := by decide +kernel

theorem primera (k : Nat) : (∃ w, Cola k w) ↔ 22≤k := by
  constructor
  · rintro ⟨w,c⟩
    apply Nat.le_of_not_gt
    intro lt
    have a := extiende c 21 (by omega)
    have b := acota a
    have d : w<141 := by
      change 31381059609*w≤4398046511104 at b
      omega
    have f := List.all_eq_true.mp finito w (List.mem_range.mpr d)
    simp [cumple,a.1,a.2] at f
  intro h
  exact ⟨167,extiende (k:=22) (by unfold Cola; decide +kernel) k h⟩

theorem umbral {k : Nat} (m : Mejora (2*k+1) (2^(2*k+1))) : 22≤k := by
  obtain ⟨l,w,d,a,p⟩ := necesario m
  exact (primera k).mp ⟨_,completa d a p⟩


def Rastro (k j v : Nat) :=
  ∃ i l w, i+1+l=j ∧ iterar i v%2=1 ∧ T (iterar i v)=2^l+w ∧
    0<w ∧ Cola k (2^(2*k-l)*w)

theorem vuelta {k j v : Nat} (r : Rastro k j v) (hj : j≤2*k+1) :
    iterar j v=1+3^(k+1) := by
  obtain ⟨i,l,w,d,p,b,_,e⟩ := r
  have cae (n : Nat) : iterar (n+l) (2^n*w)=iterar l w ∧
      Reinicios.peso (n+l) (2^n*w)=Reinicios.peso l w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n+1+l=n+l+1 by omega,Nat.pow_succ',Nat.mul_assoc,iterar,Reinicios.peso,
        Salidas.paso (2^n*w) (Or.inl rfl),show 2*(2^n*w)%2=0 by omega,Nat.zero_add]
      exact ih
  have h := cae (2*k-l)
  rw [show 2*k-l+l=2*k by omega,e.1,e.2] at h
  have a := (alzar l w 1).1
  rw [Nat.mul_one,←h.1,←h.2,Nat.mul_one] at a
  rw [←d,sumar (i+1),sumar i,show iterar 1 (iterar i v)=T (iterar i v) by rfl,b,Nat.add_comm _ w]
  exact a

theorem criterio (k : Nat) :
    Mejora (2*k+1) (2^(2*k+1)) ↔
    ∃ z j, 0<z ∧ 3 ∣ z+1 ∧ (j<2*k+1 ∨ j=2*k+1 ∧ z<2^(2*k+1)) ∧
      ((iterar j z=1 ∧ Rastro k j (3*z+2)) ∨
       (iterar j (3*z+2)=1 ∧ Rastro k j z)) := by
  constructor
  · rintro ⟨z,j,hz,dv,lt,c⟩
    unfold Coincide at c
    rw [potencia,pareja] at c
    refine ⟨z,j,hz,dv,lt,?_⟩
    rcases c with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨a.symm,reconstruye b.symm (distinto a.symm b.symm lt) (by omega)⟩
    have u := piso a.symm
    exact Or.inr ⟨a.symm,reconstruye b.symm (by omega) (by omega)⟩
  rintro ⟨z,j,hz,dv,lt,c⟩
  refine ⟨z,j,hz,dv,lt,?_⟩
  unfold Coincide
  rw [potencia,pareja]
  rcases c with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨a.symm,(vuelta b (by omega)).symm⟩
  exact Or.inr ⟨a.symm,(vuelta b (by omega)).symm⟩

set_option maxHeartbeats 10000000 in
theorem unica {w : Nat} (e : Cola 22 w) : w=167 := by
  have a := acota e
  change 94143178827*w≤17592186044416 at a
  have f : (List.range 187).all (fun u => !cumple 22 u || u == 167) = true := by
    decide +kernel
  have g := List.all_eq_true.mp f w (List.mem_range.mpr (by omega))
  simpa [cumple,e.1,e.2] using g

theorem cuarentaCinco : ¬Mejora 45 (2^45) := by
  intro m
  have aux : ∀ j v, j≤45 → ¬Rastro 22 j v := by
    rintro j v hj ⟨i,l,w,d,p,b,_,e⟩
    have g := unica e
    have lt : 44≤l := by
      apply Nat.le_of_not_gt
      intro h
      have u : 2 ∣ 2^(2*22-l)*w :=
        Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (show 1≤2*22-l by omega)) _
      omega
    have ll : l=44 := by omega
    rw [ll] at b g
    change 1*w=167 at g
    unfold T at b
    split at b <;> omega
  obtain ⟨z,j,_,_,lt,c⟩ := (criterio 22).mp m
  rcases c with ⟨_,h⟩|⟨_,h⟩ <;> exact aux _ _ (by omega) h

#print axioms frontera
#print axioms reconstruye
#print axioms acota
#print axioms primera
#print axioms umbral
#print axioms criterio
#print axioms cuarentaCinco
end TresMarcas.Ultimo.Potencias
