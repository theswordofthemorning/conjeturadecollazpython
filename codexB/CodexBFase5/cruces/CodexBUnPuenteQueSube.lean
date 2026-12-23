import CodexBAlturaLibre

/- Codex B · R214. Aun exigiendo un aumento por un factor
   prescrito, la imagen de cualquier casilla abierta cubre
   otra progresión con tres bits y más tritos. -/
namespace CodexBUnPuenteQueSube
open CodexBAntesDeDosImpares (sigue)
open CodexBVallesYAltos (Valle Sube periodo)
open CodexBCancelaLaSubida (normal)
open CodexBDocePuentes (Puente)
open CodexBSubidasDesdeVeinte (Abierto)
open CodexBAlturaLibre (cumbre suelta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b r s t u v k m n H B K : ℕ}
set_option maxHeartbeats 2000000

theorem igual (p : Valle a) (g : r≡a [MOD 72]) : Valle r :=
  (periodo r).1.mpr (by rw [show r%72=a%72 from g];exact (periodo _).1.mp p)

theorem alista (p : Valle b) (c : b%9=5) (x t : ℕ) :
    ∃ m q, x+3^t*m=32*q+27 ∧ (27*q+23)≡b [MOD 72] ∧ Valle (27*q+23) := by
  let h := 3*(b+1)
  obtain ⟨m,_,f⟩ := CodexBDosOrdenesUnPeso.fija (by decide : 0<256)
    ((show Nat.Coprime 3 256 by decide).pow_left t) x (32*h+27)
  unfold Nat.ModEq h at f
  have g : (x+3^t*m)%32=27 := by omega
  obtain ⟨q,r⟩ := (show ∃ q,x+3^t*m=32*q+27 from ⟨(x+3^t*m)/32,by omega⟩)
  have u : 27*q+23≡b [MOD 72] := by unfold Nat.ModEq;omega
  exact ⟨_,_,r,u,igual p u⟩

theorem crece (p : Abierto a) (u : Valle b) (e : b%9=5) (H B K : ℕ) :
    ∃ s m, s≡b [MOD 72] ∧ Valle s ∧
      ∀ j, ∃ r, B<r ∧ r≡a [MOD 72*3^H] ∧ Puente r (s+72*3^m*j) ∧ 2^K*r<s+72*3^m*j := by
  obtain ⟨x,t,g⟩ := CodexBAlturaLibre.todos p H B K
  obtain ⟨n,q,l,c,d⟩ := alista u e x t
  refine ⟨_,t+1,c,d,fun j=>?_⟩
  let k := x+3^t*(n+256*j)
  let y := 27*q+23+72*3^(t+1)*j
  have k₀ : k=32*(q+8*3^t*j)+27 := by
    unfold k;rw [mul_add,←add_assoc,l];ring
  have s : sigue k=y := by unfold y;rw [k₀,cumbre,pow_succ];ring
  have v : Valle y := igual d (by
    unfold y Nat.ModEq
    rw [mul_assoc,Nat.add_mul_mod_self_left])
  obtain ⟨r,a₀,b₀,w⟩ := g (n+256*j)
  change k%3=0 at r
  have m : k%32=27 := by rw [k₀];omega
  obtain ⟨z,i⟩ := suelta r m (by rw [s];exact v)
  rw [s] at z i
  refine ⟨normal k,a₀,b₀,z,?_⟩
  change 2^(K+1)*normal k≤k at w
  rw [pow_succ',mul_assoc] at w
  change 2^K*normal k<y
  omega

end CodexBUnPuenteQueSube
#print axioms CodexBUnPuenteQueSube.alista
#print axioms CodexBUnPuenteQueSube.crece
