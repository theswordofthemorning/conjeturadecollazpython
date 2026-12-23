import CodexBProgresionCopia

/- Codex B · Durante todo el periodo, cada nombre y cada altura tienen
   su propia fórmula afín en el parámetro del origen. -/
namespace CodexBVueltasAfines
open Salidas Reinicios CodexBCopia CodexBArbolCima CodexBCertificadoLocal
open CodexBMarcasAltura CodexBFila CodexBRecorrido CodexBCima CodexBCierreCima
open CodexBProgresionCopia
variable {K H x : ℕ}

def Serie (M x : ℕ) := CodexBRecorrido.Vuelve x ∧
  (∀ t, Replica x (x+M*t)) ∧
  ∀ j, ∃ a b, 0<a ∧ 0<b ∧ ∀ t,
    L^[j] (x+M*t)=L^[j] x+a*t ∧ cima (L^[j] (x+M*t))=cima (L^[j] x)+b*t

theorem afines (w : Modelo K H x) : Serie (Modulo K H) x := by
  have p := w.1
  obtain ⟨b,A,e,g,cap,f⟩ := traslada w
  refine ⟨cierre p e,copia w,?_⟩
  intro j
  have y := (dentro e p j).2.1
  have h : 0<H := w.2.1
  obtain ⟨c,k,m,_,_,_⟩ := f 0
  have q := (m.pico y e).1
  obtain ⟨i1,t1,h1⟩ := CodexBPrimerExceso.hasta y
  obtain ⟨i2,t2,h2⟩ := CodexBPrimerExceso.hasta q
  have l1 := menos h cap (show Llega b i1 _ from ⟨t1,h1⟩)
  have l2 := menos h cap (show Llega b i2 _ from ⟨t2,h2⟩)
  refine ⟨CodexBTraslado.paso H i1 (L^[j] x)*A,
      CodexBTraslado.paso H i2 (cima (L^[j] x))*A,by unfold CodexBTraslado.paso;positivity,
      by unfold CodexBTraslado.paso;positivity,?_⟩
  intro n
  obtain ⟨c1,k1,m1,v1,z1,s1⟩ := f n
  rw [←z1] at v1 ⊢
  obtain ⟨r1,r2,_⟩ := m1.vuelta e v1 p j
  exact ⟨r1.trans (s1 _ _ y l1.le t1),r2.trans (s1 _ _ q l2.le t2)⟩

end CodexBVueltasAfines
#print axioms CodexBVueltasAfines.afines
