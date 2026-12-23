import CodexBRetrasoV

/- Codex B · Trazado de 9, 69 y 75, con plazos arbitrariamente largos.
   Quedarse primero con el menor de cada destino puede estropear la
   mejor selección de tramos disjuntos. -/
namespace CodexBTresHojas
open Salidas Finset CodexBReglaV CodexBCancelarV CodexBHojaV CodexBReglasHojas
open CodexBEmpaque CodexBMedidaV CodexBRetrasoV
variable {x y z d i n k : ℕ} {s : Finset ℕ}

def Trampa (x y z d : ℕ) :=
  x<y ∧ y<z ∧ Activas Cancela d {x,z} ∧ Activas Cancela d {y} ∧
  iterar d y=iterar d z ∧ ¬Cancela d {x,y}

theorem central : Activas Cancela 8 {9,75} ∧ Activas Cancela 8 {69} := by
  have h (s : Finset ℕ) (f : ∀ x∈s, Hoja x ∧ 2< iterar 8 x)
      (v : ∀ x∈s, ∀ y∈s, ∀ i<9, ∀ j<9, iterar i x=iterar j y → x=y ∧ i=j) :
      Activas Cancela 8 s :=
    ⟨(equiv (fun x p=>(f x p).1)).mpr (fun x p y q i a j b=>v x p y q i
      (Nat.lt_succ_of_le a) j (Nat.lt_succ_of_le b)),f⟩
  exact ⟨h _ (by decide +kernel) (by decide +kernel),h _ (by decide +kernel) (by decide +kernel)⟩

theorem orden (e : x<y) (n : ℕ) : cadena x n<cadena y n := by
  induction n with
  | zero => exact e
  | succ n h =>
    simp only [cadena,Function.iterate_succ_apply',otra]
    unfold cadena at h
    omega

theorem cabe (e : x<2^d) (n : ℕ) : cadena x n<2^(6*n+d) := by
  induction n with
  | zero => simpa [cadena] using e
  | succ n h =>
    rw [show 6*(n+1)+d=6+(6*n+d) by omega,pow_add]
    rw [show cadena x (n+1)=64*cadena x n+21 by rw [cadena,Function.iterate_succ_apply'];rfl]
    norm_num
    omega

theorem ejemplo (n : ℕ) :
    Trampa (cadena 9 n) (cadena 69 n) (cadena 75 n) (6*n+8) := by
  have g := CodexBRetrasoV.separa central.1 (by decide) (by decide +kernel) n
  have h := CodexBRetrasoV.separa central.2 (by decide) (by decide +kernel) n
  simp only [image_insert,image_singleton] at g h
  refine ⟨orden (by decide) n,orden (by decide) n,g,h,?_,?_⟩
  · rw [despues (show Hoja 69 by decide) n (by decide : 0<8),
      despues (show Hoja 75 by decide) n (by decide : 0<8)]
    decide
  intro p
  have e : iterar (6*n+3) (cadena 69 n)=iterar (6*n+3+2) (cadena 9 n) := by
    rw [show 6*n+3+2=6*n+5 by omega,despues (by decide : Hoja 69) n (by decide : 0<3),
      despues (by decide : Hoja 9) n (by decide : 0<5)]
    decide
  have f := p _ (mem_insert_of_mem (mem_singleton_self _)) _ (mem_insert_self _ _) _ _ (by omega) e
  have := (unica (CodexBHojaV.hojas (by decide : Hoja 9) n)
    (CodexBHojaV.hojas (by decide : Hoja 69) n) f.symm).1
  omega

theorem niveles (k : ℕ) : ∃ x y z, z<32^(6*k+4) ∧ Trampa x y z (5*(6*k+4)) := by
  have e : 5*(6*k+4)=6*(5*k+2)+8 := by omega
  rw [show 32^(6*k+4)=(2:ℕ)^(5*(6*k+4)) by rw [pow_mul];rfl,e]
  exact ⟨_,_,_,cabe (by decide : 75<2^8) _,ejemplo _⟩

end CodexBTresHojas

#print axioms CodexBTresHojas.central
#print axioms CodexBTresHojas.ejemplo
#print axioms CodexBTresHojas.niveles

