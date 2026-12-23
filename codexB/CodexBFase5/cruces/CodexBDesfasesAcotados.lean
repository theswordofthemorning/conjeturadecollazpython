import CodexBDensidadCero

/- Codex B · Un destino fijo z puede reunir una proporción positiva
   de viajeros. Si se acotan a la vez las discrepancias de fecha T y
   de peso en algún encuentro, la proporción se hace cero. -/
namespace CodexBDesfasesAcotados
open Salidas Reinicios CodexBSaldoAtajo CodexBSaldoRelativo CodexBMediaComun
open CodexBClaseComun (Clase)
open CodexBRelojDeClase
open CodexBDensidadCero (casillas finitos menor)
open Filter Topology
variable {z a b p q B x : ℕ}

def Exacto (z a b p q x : ℕ) :=
  ∃ d e, iterar d x=iterar e z ∧ a+d=b+e ∧ p+peso d x=q+peso e z

def Acotado (z B x : ℕ) :=
  ∃ d e, iterar d x=iterar e z ∧ d≤e+B ∧ e≤d+B ∧
    peso d x≤peso e z+B ∧ peso e z≤peso d x+B

def Pareja (z x : ℕ) := ∃ d, iterar d x=iterar d z ∧ peso d x=peso d z

theorem cobra (h : Exacto z a b p q x) (c m : ℕ) :
    Casilla z c m (b+c*q) (a+c*p) x := by
  obtain ⟨d,e,g,j,k⟩ := h
  refine ⟨d+peso d x,e+peso e z,by rw [mapa,mapa,g],?_⟩
  rw [cuenta,cuenta,show a+c*p+(d+c*peso d x)=a+d+c*(p+peso d x) by ring,j,k,
    show b+c*q+(e+c*peso e z)=b+e+c*(q+peso e z) by ring]

theorem fijo (v : 0<z) (a b p q : ℕ) : Comun (Exacto z a b p q) 0 := by
  apply casillas v
  intro L
  obtain ⟨c,m,l,r⟩ := suficientes v L
  exact ⟨c,m,_,_,l,r,fun _ h=>cobra h c m⟩

theorem comun (v : 0<z) (B : ℕ) : Comun (Acotado z B) 0 := by
  have h : Comun (fun x=>∃ a≤B, ∃ b≤B, ∃ p≤B, ∃ q≤B, Exacto z a b p q x) 0 :=
    finitos B fun a=>finitos B fun b=>finitos B fun p=>finitos B (fijo v a b p)
  apply menor h
  rintro x ⟨d,e,f,t,g,k,j⟩
  exact ⟨e-d,by omega,d-e,by omega,peso e z-peso d x,by omega,
    peso d x-peso e z,by omega,d,e,f,by omega,by omega⟩

theorem pareja (v : 0<z) : Comun (Pareja z) 0 := by
  apply menor (fijo v 0 0 0 0)
  rintro x ⟨d,g,t⟩
  exact ⟨d,d,g,rfl,by rw [t]⟩

theorem libre_y_acotado (v : 0<z) : ∃ μ, Comun (Clase z) μ ∧ 0<μ ∧
    ∀ B, Comun (Acotado z B) 0 ∧ ∀ a b, 0<b →
      Tendsto (CodexBClaseReloj.proporcion (Acotado z B) (Clase z) a b) atTop (𝓝 0) := by
  obtain ⟨μ,g,t⟩ := CodexBClaseComun.positiva v
  exact ⟨μ,g,t,fun L=>⟨comun v L,CodexBDensidadCero.relativa v (comun v L)⟩⟩

end CodexBDesfasesAcotados
#print axioms CodexBDesfasesAcotados.fijo
#print axioms CodexBDesfasesAcotados.comun
#print axioms CodexBDesfasesAcotados.pareja
#print axioms CodexBDesfasesAcotados.libre_y_acotado
