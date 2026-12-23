import CodexBCincoEntradasAValles

/- Codex B · R211. El mapa residual de los valles está
   completamente conectado a un puente. Se fija el valor
   de llegada, no sólo su clase. En el origen se puede
   imponer un número arbitrario de tritos adicionales. -/
namespace CodexBCadaValleDesdeTodos
open CodexBVallesYAltos (Valle Sube)
open CodexBDocePuentes (Puente extremos sitio)
open CodexBDestinosDeLosPuentes (destino)
open CodexBCincoEntradasAValles (Entrada dos cuatro seis cero siete)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a x r s t u v H B : ℕ}
set_option maxHeartbeats 1800000

def Nodo (x : ℕ) := x=0 ∨ Valle x

theorem elige (h : Valle a) (p : u%3≠0) (H B : ℕ) : Entrada u a H B := by
  have g := h.2
  unfold Sube at g
  rcases (show a%8=0 ∨ a%8=2 ∨ a%8=4 ∨ a%8=6 ∨ a%8=7 by omega) with e|e|e|e|e
  · exact cero h p e H B
  · exact dos h p e H B
  · exact cuatro h p e H B
  · exact seis h p e H B
  exact siete h p e H B

theorem todos (h : Valle a) (p : Nodo v) (H B : ℕ) :
    ∃ r, B<r ∧ r≡a [MOD 72*3^H] ∧ Valle r ∧ Puente r v := by
  obtain ⟨u,q,rfl⟩ := destino p
  obtain ⟨r,k,b,e,f⟩ := elige h q H B
  refine ⟨r,k,?_,(extremos f).1,f⟩
  have m : Nat.Coprime 8 (3^(H+2)) := (show Nat.Coprime 8 3 by decide).pow_right _
  rw [show 72*3^H=8*3^(H+2) by rw [add_comm H,pow_add,←mul_assoc];rfl]
  exact (Nat.modEq_and_modEq_iff_modEq_mul m).mp ⟨b,e⟩

theorem copias (h : Valle a) (p : Nodo v) (H B : ℕ) :
    ∃ k>B, Puente (a+72*3^H*k) v := by
  have q : 0<72*3^H := by positivity
  obtain ⟨r,k,b,_,e⟩ := todos h p H (a+72*3^H*B)
  obtain ⟨j,f⟩ := (Nat.modEq_iff_dvd' (by omega : a≤r)).mp b.symm
  have u : r=a+72*3^H*j := by omega
  exact ⟨j,Nat.lt_of_mul_lt_mul_left (by omega : 72*3^H*B<72*3^H*j),by rw [←u];exact e⟩

theorem dos_destinos (h : Valle a) (p : Nodo v) (q : Nodo x) (g : x≠v) (H B : ℕ) :
    ∃ r s, B<r ∧ r<s ∧ r≡s [MOD 72*3^H] ∧ Puente r v ∧ Puente s x ∧ ¬Puente s v := by
  obtain ⟨r,t,c,_,u⟩ := todos h p H B
  obtain ⟨s,l,d,_,w⟩ := todos h q H r
  exact ⟨r,s,t,l,c.trans d.symm,u,w,fun f=>g (CodexBUnaCimaPorValle.funcional w f)⟩

theorem universal (h : Valle a) (H B : ℕ) (f : ℕ → ℕ)
    (g : ∀ v, Nodo v → ∀ k>B, Puente (a+72*3^H*k) v → f (a+72*3^H*k)=v) :
    ∀ v, Nodo v → ∃ k>B, f (a+72*3^H*k)=v := by
  intro v p
  obtain ⟨k,l,q⟩ := copias h p H B
  exact ⟨k,l,g _ p k l q⟩

end CodexBCadaValleDesdeTodos
#print axioms CodexBCadaValleDesdeTodos.elige
#print axioms CodexBCadaValleDesdeTodos.todos
#print axioms CodexBCadaValleDesdeTodos.copias
#print axioms CodexBCadaValleDesdeTodos.dos_destinos
#print axioms CodexBCadaValleDesdeTodos.universal
