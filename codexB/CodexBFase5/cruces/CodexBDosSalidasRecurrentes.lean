import CodexBMapaRecurrente

/- Codex B · Una bifurcación que se sigue moviendo no sirve por sí
   sola. Una pareja fija de dibujos y una separación fija tienen
   que reaparecer juntas en el mismo recorrido. -/
namespace CodexBDosSalidasRecurrentes
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue)
open CodexBTramosDeUves (Trazo)
open CodexBCongruenciaDeTramos (recorta espejo junta)
open CodexBMapaRecurrente
open CodexBRedFuncional (mantiene)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y b d i j m n N : ℕ}
set_option maxHeartbeats 1500000

theorem excluye (h : Bifurca w b) : ¬Unica w b := by
  obtain ⟨x,y,d,l,r,⟨e,g⟩,a⟩ := h
  rintro ⟨N,s⟩
  obtain ⟨i,f,t,u⟩ := a N
  have v := junta (espejo (recorta t (Nat.le_succ _))) (junta e (recorta u (Nat.le_succ _)))
  exact g (junta t (junta (s _ _ f.le (by omega) (by omega) v) (espejo u)))

theorem busca (h : ¬Unica w b) (N : ℕ) :
    ∃ i d, N ≤ i ∧ 0<d ∧ d≤techo b ∧ Distintas (sigue^[i] w) (sigue^[i+d] w) b := by
  have e : ¬Paso w b N := fun f=>h ⟨N,f⟩
  unfold Paso at e
  push Not at e
  obtain ⟨i,j,t,l,u,f,g⟩ := e
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  exact ⟨i,d,t,by omega,by omega,f,g⟩

theorem reaparece (p : viajero w) (h : ¬Unica w b) : Bifurca w b := by
  classical
  choose i d f g r e using busca h
  let c (j : ℕ) := casilla (sigue^[j] w) (b+1)
  let dato (m : ℕ) := ((⟨d m,Nat.lt_succ_of_le (r m)⟩ : Fin (techo b+1)),c (i m),c (i m+d m))
  obtain ⟨a,q⟩ := Finite.exists_infinite_fiber dato
  have z := Set.infinite_coe_iff.mp q
  obtain ⟨m,u,_⟩ := z.exists_gt 0
  refine ⟨_,_,_,g m,r m,e m,fun N=>?_⟩
  obtain ⟨n,v,t⟩ := z.exists_gt N
  have k : dato m=dato n := Eq.trans (show dato m=a from u) (Eq.symm (show dato n=a from v))
  have b₀ : d m=d n := congrArg (fun s=>s.1.val) k
  have b₁ : c (i m)=c (i n) := congrArg (fun s=>s.2.1) k
  have b₂ : c (i m+d m)=c (i n+d n) := congrArg (fun s=>s.2.2) k
  refine ⟨i n,t.trans_le (f n),casilla_vale (mantiene p _).1 (mantiene p _).1 b₁,?_⟩
  rw [←b₀] at b₂
  exact casilla_vale (mantiene p _).1 (mantiene p _).1 b₂

theorem equivalente (p : viajero w) : Unica w b ↔ ¬Bifurca w b :=
  ⟨fun h e=>excluye e h,fun h=>Classical.byContradiction (fun e=>h (reaparece p e))⟩

theorem fuga (p : viajero w) :
    (∀ b, Bifurca w b) ↔ Function.Injective (fun i=>sigue^[i] w) := by
  have a : CodexBFugaEnLaRed.RepiteF w ↔ ∃ d, Cola w d := by
    exact ⟨fun ⟨m,d,t,e⟩=>⟨d,m,d,t,le_rfl,e⟩,fun ⟨_,m,d,t,_,e⟩=>⟨m,d,t,e⟩⟩
  have r := (CodexBFugaEnLaRed.fuga (x:=w) (by have := CodexBEncuentroDieciseis.grande p;omega))
  have g := (CodexBFugaEnLaRed.fiel (x:=w) (by have := CodexBEncuentroDieciseis.grande p;omega))
  rw [CodexBEntradaDeTodos.propio p] at r g
  rw [←r,←CodexBEntrada.fuga,g,a]
  constructor
  · rintro h ⟨d,m,k,l,u,e⟩
    exact excluye (h d) (necesaria ⟨m,k,l,by omega,e⟩)
  intro h b
  exact reaparece p (fun s=>h ⟨_,induccion p s⟩)

end CodexBDosSalidasRecurrentes
#print axioms CodexBDosSalidasRecurrentes.excluye
#print axioms CodexBDosSalidasRecurrentes.reaparece
#print axioms CodexBDosSalidasRecurrentes.equivalente
#print axioms CodexBDosSalidasRecurrentes.fuga
