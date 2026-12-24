import CodexBAvocetasComprobarElPaso

/- Codex B · R775 · Avocetas. El último tiempo se puede fijar en cuatro. Se examinan las dos orientaciones, con un máximo de diez ecuaciones por pareja y por casilla. -/
namespace CodexBAvocetasTablaDeLasDosReuniones
open CodexBAvocetasRectasDeCuatroRelojes
open CodexBAvocetasComprobarElPaso
open CodexBAvocetasCopias (puntas)
open CodexBPendientesImpares (Cita)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def rectas (r c p q : ℕ) :=
  (((List.range 5).map (fun i=>linea r c p q i 4)) ++
    ((List.range 5).map (fun j=>linea r c p q 4 j))).filter acepta

def queda (r c p q s : ℕ) :=
  (rectas r c 0 p).any fun f=>(rectas r c q s).any (compatible c f)

variable {r c p q s X Z : ℕ}

theorem incluye (h : Cita 4 (r+16*X+(c+16*(X+Z))*p) (r+16*X+(c+16*(X+Z))*q)) :
    ∃ f∈rectas r c p q, f.pasa X Z := by
  rw [puntas] at h
  simp only [rectas,List.mem_filter,List.mem_append,List.mem_map,List.mem_range]
  rcases h with ⟨i,l,e⟩|⟨j,l,e⟩
  · have a := cumple l le_rfl r c p q X Z e
    exact ⟨_,⟨Or.inl ⟨i,by omega,rfl⟩,admite a⟩,a⟩
  have a := cumple le_rfl l r c p q X Z e.symm
  exact ⟨_,⟨Or.inr ⟨j,by omega,rfl⟩,admite a⟩,a⟩

theorem registra (h : Cita 4 (r+16*X) (r+16*X+(c+16*(X+Z))*p))
    (b : Cita 4 (r+16*X+(c+16*(X+Z))*q) (r+16*X+(c+16*(X+Z))*s))
    (l : 9<c+16*(X+Z)) (u : (c+16*(X+Z))%9=0) : queda r c p q s=true := by
  obtain ⟨f,m,a⟩ := incluye (p:=0) (r:=r) (c:=c) (X:=X) (Z:=Z) (q:=p) (by simpa using h)
  obtain ⟨g,n,d⟩ := incluye b
  simp only [queda,List.any_eq_true]
  exact ⟨f,m,g,n,admite_dos a d l u⟩

set_option maxHeartbeats 9000000 in
theorem tabla : ∀ r<16, ∀ z<16, queda r (r+z+1) 1 2 3=false ∧
    queda r (r+z+1) 2 1 3=false ∧ queda r (r+z+1) 3 1 2=false := by decide +kernel

end CodexBAvocetasTablaDeLasDosReuniones
#print axioms CodexBAvocetasTablaDeLasDosReuniones.incluye
#print axioms CodexBAvocetasTablaDeLasDosReuniones.registra
#print axioms CodexBAvocetasTablaDeLasDosReuniones.tabla
