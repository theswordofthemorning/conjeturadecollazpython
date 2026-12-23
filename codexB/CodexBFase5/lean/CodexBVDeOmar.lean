import CodexBExcepcionV

/- Codex B · Primer encuentro clásico en un vértice elegido.
   Las fechas m,n son las de entrada en la V. La orientación fija
   da la rama par al primer residuo y la impar al segundo. -/
namespace CodexBVDeOmar
open IgualdadIdentitaria CodexBVertice CodexBPrimeraV
open CodexBResiduoTrazo CodexBVPrescrita CodexBExcepcionV
variable {v x y m n J K r s : ℕ}

def Cita (v J K m n : ℕ) := ∀ r<modulo J K, ∀ s<modulo J K,
  ∃ x y, Desde J K r x ∧ Desde J K s y ∧
    camino (m-1) x=2*v ∧ camino (n-1) y=impar v ∧
    camino m x=v ∧ camino n y=v ∧ Unico x y m n

theorem primera (g : EsV v) (t : 0<m) (p : 0<n) :
    Cita v J K m n ↔ Ofrece v J K (m-1) (n-1) := by
  constructor
  · intro h r a s b
    obtain ⟨x,y,u,f,l,w,_,_,e⟩ := h r a s b
    exact ⟨x,y,u,f,necesarios g l w (by rwa [Nat.sub_add_cancel t,Nat.sub_add_cancel p])⟩
  intro h r a s b
  obtain ⟨x,y,u,f,k⟩ := h r a s b
  have e := clasica k
  rw [Nat.sub_add_cancel t,Nat.sub_add_cancel p] at e
  exact ⟨x,y,u,f,e⟩

theorem criterio (g : EsV v) (a : 1<modulo J K)
    (u : corte J K<m) (t : corte J K<n) :
    Cita v J K m n ↔ 4<v ∧ (v%18=4 ∨ v%18=16) := by
  have z : 2≤corte J K := by unfold corte;omega
  rw [primera g (by omega : 0<m) (by omega : 0<n),←lugares g]
  exact ⟨fun h=>completa g (by omega) h a,fun h=>mixto g h (by omega) (by omega)⟩

theorem padres (g : EsV v) (u : 239016≤m) (t : 239016≤n) :
    Cita v 16 2 m n ↔ 4<v ∧ (v%18=4 ∨ v%18=16) := by
  rw [primera g (by omega : 0<m) (by omega : 0<n),←lugares g]
  exact ⟨fun h=>completa g (by omega) h (by decide),
    fun h=>CodexBVPrescrita.padres g h (by omega) (by omega)⟩

theorem todas (g : EsV v) : ∃ u, (u=v ∨ u=4*v) ∧ EsV u ∧ Identicos u v ∧
    ∀ m≥239016, ∀ n≥239016, Cita u 16 2 m n := by
  obtain ⟨u,h,e,t,p⟩ := copia g
  exact ⟨u,h,e,p,fun _ a _ b=>(padres e a b).mpr ((lugares e).mp t)⟩

end CodexBVDeOmar

#print axioms CodexBVDeOmar.primera
#print axioms CodexBVDeOmar.criterio
#print axioms CodexBVDeOmar.padres
#print axioms CodexBVDeOmar.todas

