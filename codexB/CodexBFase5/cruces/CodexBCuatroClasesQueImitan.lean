import CodexBUnPuenteQueSube

/- Codex B · R215. A partir de un valle abierto se prescribe
   una palabra arbitraria en cuatro clases. En cada puente se
   exige una expansión por el factor solicitado. Un solo puente
   más entrega exactamente el destino, que puede ser el cero. -/
namespace CodexBCuatroClasesQueImitan
open CodexBVallesYAltos (Valle Sube periodo)
open CodexBDocePuentes (Puente Ruta extremos)
open CodexBSubidasDesdeVeinte (Abierto)
open CodexBUnPuenteQueSube (crece igual)
open CodexBCadaValleDesdeTodos (Nodo todos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b r s t u v k m n H B K : ℕ}
set_option maxHeartbeats 1750000

def Cuatro (a : ℕ) := Abierto a ∧ a%9=5
instance (a : ℕ) : Decidable (Cuatro a) := by unfold Cuatro;infer_instance

theorem clases : ((Finset.range 72).filter Cuatro)={23,32,50,68} := by decide +kernel

theorem hereda (p : Abierto a) (e : r≡a [MOD 72]) : Abierto r := by
  have t := e.of_dvd (by decide : 8∣72)
  exact ⟨igual p.1 e,by rw [show r%8=a%8 from t];exact p.2⟩

def Cadena (v : ℕ) (c K z : ℕ → ℕ) (n : ℕ) :=
  (∀ i<n, Puente (z i) (z (i+1)) ∧ z (i+1)≡c i [MOD 72] ∧ 2^K i*z i<z (i+1)) ∧
  Puente (z n) v

theorem palabra (h : Abierto a) (g : Nodo v) (H B n : ℕ) (c K : ℕ → ℕ)
    (p : ∀ i<n, Cuatro (c i)) :
    ∃ z : ℕ → ℕ, B<z 0 ∧ z 0≡a [MOD 72*3^H] ∧ Cadena v c K z n := by
  induction n generalizing a H B c K with
  | zero =>
    obtain ⟨r,l,e,_,j⟩ := todos h.1 g H B
    exact ⟨fun _=>r,l,e,fun i t=>False.elim (by omega),j⟩
  | succ n ih =>
    obtain ⟨f,b⟩ := p 0 (by omega)
    obtain ⟨s,m,w,_,j⟩ := crece h f.1 b H B (K 0)
    obtain ⟨z,u,t,d⟩ := ih (hereda f w) m s (fun i=>c (i+1)) (fun i=>K (i+1))
      (fun i l=>p (i+1) (by omega))
    obtain ⟨q,k⟩ := (Nat.modEq_iff_dvd' u.le).mp t.symm
    have e : z 0=s+72*3^m*q := by omega
    obtain ⟨r,l,x,y,i⟩ := j q
    rw [←e] at y i
    let z' : ℕ → ℕ := fun i=>Nat.casesOn i r z
    refine ⟨z',l,x,?_,d.2⟩
    rintro (_|i) a₀
    · exact ⟨y,(t.of_dvd (dvd_mul_right _ _)).trans w,i⟩
    exact d.1 i (by omega)

theorem repite (h : Cuatro a) (g : Nodo v) (H B n K : ℕ) :
    ∃ z : ℕ → ℕ, B<z 0 ∧ z 0≡a [MOD 72*3^H] ∧
      (∀ i≤n, Valle (z i) ∧ z i≡a [MOD 72]) ∧
      (∀ i<n, Puente (z i) (z (i+1)) ∧ 2^K*z i<z (i+1)) ∧ Puente (z n) v := by
  obtain ⟨z,l,e,u,t⟩ := palabra h.1 g H B n (fun _=>a) (fun _=>K) (fun _ _=>h)
  refine ⟨z,l,e,?_,fun i d=>⟨(u i d).1,(u i d).2.2⟩,t⟩
  intro i k
  have p : z i≡a [MOD 72] := by
    cases i with
    | zero => exact e.of_dvd (dvd_mul_right _ _)
    | succ i => exact (u i (by omega)).2.1
  exact ⟨igual h.1.1 p,p⟩

theorem recorre {c K z : ℕ → ℕ} (h : Cadena v c K z n) : Ruta (z 0) v := by
  have t (i : ℕ) (l : i≤n) : Ruta (z 0) (z i) := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact (ih (by omega)).tail (h.1 _ l).1
  exact (t n le_rfl).tail h.2

theorem a_cero (h : Abierto a) (H B n : ℕ) (c K : ℕ → ℕ)
    (p : ∀ i<n, Cuatro (c i)) :
    ∃ z : ℕ → ℕ, B<z 0 ∧ z 0≡a [MOD 72*3^H] ∧ Cadena 0 c K z n ∧
      IgualdadIdentitaria.Identicos (CodexBAntesDeDosImpares.valor (z 0)) 1 := by
  obtain ⟨z,l,e,d⟩ := palabra h (.inl rfl : Nodo 0) H B n c K p
  exact ⟨z,l,e,d,CodexBDocePuentes.transfiere (recorre d)⟩

end CodexBCuatroClasesQueImitan
#print axioms CodexBCuatroClasesQueImitan.clases
#print axioms CodexBCuatroClasesQueImitan.palabra
#print axioms CodexBCuatroClasesQueImitan.repite
#print axioms CodexBCuatroClasesQueImitan.recorre
#print axioms CodexBCuatroClasesQueImitan.a_cero
