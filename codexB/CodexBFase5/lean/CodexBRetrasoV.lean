import CodexBDualV

/- Codex B · La copia 64x+21 añade seis pasos delante de T x.
   Un tramo de hojas disjuntas conserva la separación a todo nivel de
   esta copia si todos los destinos quedan por debajo de los primeros pasos. -/
namespace CodexBRetrasoV
open Salidas Finset CodexBReglaV CodexBCancelarV CodexBHojaV CodexBReglasHojas
open CodexBEmpaque CodexBMedidaV
variable {x y i j n d : ℕ} {s : Finset ℕ}

theorem despues (p : Hoja x) (n : ℕ) (h : 0< i) :
    iterar (6*n+i) (cadena x n)=iterar i x := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [←add_assoc,sumar,suma p,add_comm 1]
  rw [show iterar (l+1) x=iterar l (T x) by rfl]

theorem raiz (p : Hoja x) (n : ℕ) : T (cadena x n)=2^(6*n)*T x := by
  induction n with
  | zero => simp [cadena]
  | succ n a =>
    have e : T (otra (cadena x n))=2^6*T (cadena x n) := by
      have h := CodexBHojaV.hojas p n
      unfold Hoja at h
      unfold otra T
      norm_num
      split_ifs <;> omega
    rw [show cadena x (n+1)=otra (cadena x n) by rw [cadena,Function.iterate_succ_apply'];rfl,
      e,a,←mul_assoc,←pow_add,show 6+6*n=6*(n+1) by omega]

theorem antes (p : Hoja x) (h : 0< i) (f : i≤6*n+1) : T x≤ iterar i (cadena x n) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨k,g⟩ := Nat.exists_eq_add_of_le (show l≤6*n by omega)
  rw [add_comm 1,show iterar (l+1) (cadena x n)=iterar l (T (cadena x n)) by rfl,
    raiz p,g,pow_add,mul_assoc,CodexBPasoTernario.baja]
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem separa (f : Activas Cancela d s) (v : 0<d)
    (m : ∀ x∈s, ∀ y∈s, iterar d y<T x) (n : ℕ) :
    Activas Cancela (6*n+d) (s.image (fun x=>cadena x n)) := by
  constructor
  · apply (ultima _ _).mpr
    intro a h b g i j l e
    obtain ⟨x,p,rfl⟩ := mem_image.mp h
    obtain ⟨y,q,rfl⟩ := mem_image.mp g
    have u := (f.2 x p).1
    have t := (f.2 y q).1
    rw [despues t _ v] at e
    by_cases k : i=0
    · rw [k] at e
      have := (unica t (CodexBHojaV.hojas u n) e.symm).1
      omega
    by_cases w : i≤6*n
    · have := antes u (n:=n) (by omega : 0< i) (by omega)
      have := m x p y q
      omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 6*n≤ i by omega)
    rw [despues u n (by omega : 0<r)] at e
    obtain ⟨rfl,a⟩ := (equiv (fun z b=>(f.2 z b).1)).mp f.1 _ p _ q _ (by omega) d le_rfl e
    rw [show j=0 by omega]
    rfl
  intro z r
  obtain ⟨x,p,rfl⟩ := mem_image.mp r
  exact ⟨CodexBHojaV.hojas (f.2 x p).1 n, by rw [despues (f.2 x p).1 n v];exact (f.2 x p).2⟩

end CodexBRetrasoV

#print axioms CodexBRetrasoV.despues
#print axioms CodexBRetrasoV.raiz
#print axioms CodexBRetrasoV.separa

