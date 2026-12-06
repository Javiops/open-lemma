import importlib.util
import io
from pathlib import Path
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location('closedmath_serve', Path(__file__).resolve().parents[1] / 'site/serve.py')
serve = importlib.util.module_from_spec(spec)
spec.loader.exec_module(serve)


class ProxyRouteTests(unittest.TestCase):
    def test_only_intended_account_and_community_routes_are_allowlisted(self):
        for path in ('/v1/library', '/v1/library/lean-' + 'a'*64, '/v1/accounts/me', '/v1/matches', '/v1/matches/' + 'a'*8 + '-aaaa-aaaa-aaaa-' + 'a'*12, '/v1/match-entities/catalog-result-2606.12880-04', '/v1/match-entities', '/v1/graph', '/v1/work', '/v1/problems/2606.12880-04/activity'):
            self.assertIsNotNone(serve.READ.fullmatch(path), path)
        for path in ('/v1/matches', '/v1/accounts', '/v1/accounts/rotate', '/v1/problems/abc/relations', '/v1/problems/abc/vote'):
            self.assertIsNotNone(serve.WRITE.fullmatch(path), path)
        for path in ('/v1/matches/aaaaaaaa-aaaa-aaaa-aaaa-aaaaaaaaaaaa/verification', '/v1/accounts/keys', '/queue/claim', '/v1/contributions/' + 'a'*64 + '/validation'):
            self.assertIsNone(serve.WRITE.fullmatch(path), path)
        self.assertIsNone(serve.READ.fullmatch('/v1/problems/../accounts'))

    def test_fidelity_routes_only_allow_public_reads_and_authenticated_submissions(self):
        job = 'aaaaaaaa-aaaa-aaaa-aaaa-aaaaaaaaaaaa'
        for path in ('key', 'jobs/'+job, 'receipts', 'receipts/'+'b'*64):
            self.assertTrue(serve.READ.fullmatch('/v1/fidelity/'+path))
        for path in ('jobs', 'jobs/'+job+'/receipt'):
            self.assertTrue(serve.WRITE.fullmatch('/v1/fidelity/'+path))
        for path in ('key', 'receipts', 'jobs/'+job, 'jobs/'+job+'/sign'):
            self.assertFalse(serve.WRITE.fullmatch('/v1/fidelity/'+path))
        self.assertFalse(serve.READ.fullmatch('/v1/fidelity/private-key'))

    def test_proxy_forwards_auth_only_in_headers_and_never_uses_an_external_host(self):
        handler = object.__new__(serve.PilotHandler)
        handler.path = '/v1/graph?limit=1'
        handler.command = 'GET'
        handler.headers = {'Authorization': 'Bearer qa-fixture', 'Cookie': 'unrelated'}
        handler.server = type('Server', (), {'worker_port': 8896})()
        handler.wfile = io.BytesIO()
        handler.send_response = lambda status: self.assertEqual(status, 200)
        handler.send_header = lambda *args: None
        handler.end_headers = lambda: None
        with patch.object(serve.http.client, 'HTTPConnection') as connect:
            upstream = connect.return_value.getresponse.return_value
            upstream.status = 200
            upstream.read.return_value = b'{"items":[]}'
            upstream.getheader.return_value = 'application/json'
            handler.proxy()
            connect.assert_called_once_with('127.0.0.1', 8896, timeout=30)
            connect.return_value.request.assert_called_once_with('GET', '/v1/graph?limit=1', None,
                                                                {'Authorization': 'Bearer qa-fixture'})
            self.assertEqual(handler.wfile.getvalue(), b'{"items":[]}')


if __name__ == '__main__':
    unittest.main()
